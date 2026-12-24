// @name Claude
// 思路：
// 1. 推演全部子弹的反弹轨迹（含擦墙角时的歧义分支），在几百条候选机动计划里找能活下来的。
// 2. 为每个敌人采样多条未来轨迹，枚举直射与反弹弹道，按命中期望选射角，并计入反弹自伤。
// 3. 用对决模型估计双方谁先转到位、谁先冷却好、来不来得及躲，决定压上、回避还是开火。
// 4. 网格寻路绕墙，前往能看见目标的位置；长时间隔墙对峙时逐步提高推进意愿。
const CFG = {
  HZ: 36, NT: 72, ET: 44, DH: 30,
  FIRE: 0.06, GAMMA: 0.965, HOLD: 0, HOLDD: 260, UNI: 44,
  DPREF: 160, DMIN: 100,
  NP: 170, WS: 100, WD: 60, WN: 5, LAM: 1.15, BASEQ: 0.06, EAIM: 0.85, WHIT: 0.9, STICK: 2.5, SOFT: 12, PN: 8, AMB: 1, DSC: 0.97, OWNW: 0.8, FFAW: 0.5, DOOM: 1, X1: 60, X2: 300, NOLOS: 1000, FREE: 0.1
};
const TR = 0.17, GS = 60, CELL = 10;
const abs = Math.abs, cos = Math.cos, sin = Math.sin, atan2 = Math.atan2, sqrt = Math.sqrt, PI = Math.PI;
const wrap = a => { while (a > PI) a -= 2 * PI; while (a < -PI) a += 2 * PI; return a; };
const clamp = (v, a, b) => v < a ? a : v > b ? b : v;
let W = 1200, H = 720, BW = 601, walls = [], inited = false;
let BL, BL2, GW, GH, GRID;            // 坦克可通行位图、寻路网格
let rs = 20240607;
const rnd = () => { rs = (Math.imul(rs, 1103515245) + 12345) & 0x7fffffff; return rs / 0x80000000; };

// ---------- 初始化 ----------
function mark(bm, r) {
  const r2 = r * r;
  for (let j = 0; j * 2 <= H; j++) for (let i = 0; i < BW; i++) {
    const x = i * 2, y = j * 2;
    if (x < r || y < r || x > W - r || y > H - r) bm[j * BW + i] = 1;
  }
  for (const w of walls) {
    const x0 = w[0], y0 = w[1], x1 = x0 + w[2], y1 = y0 + w[3];
    const i0 = Math.max(0, Math.ceil((x0 - r) / 2)), i1 = Math.min(BW - 1, Math.floor((x1 + r) / 2));
    const j0 = Math.max(0, Math.ceil((y0 - r) / 2)), j1 = Math.min(H >> 1, Math.floor((y1 + r) / 2));
    for (let j = j0; j <= j1; j++) {
      const y = j * 2, dy = y < y0 ? y0 - y : y > y1 ? y - y1 : 0;
      for (let i = i0; i <= i1; i++) {
        const x = i * 2, dx = x < x0 ? x0 - x : x > x1 ? x - x1 : 0;
        if (dx * dx + dy * dy < r2) bm[j * BW + i] = 1;
      }
    }
  }
}
const buckets = {};
function getBuckets(r) {
  if (buckets[r]) return buckets[r];
  const nx = Math.ceil(W / GS), ny = Math.ceil(H / GS), cells = [];
  for (let i = 0; i < nx * ny; i++) cells.push([]);
  for (const w of walls) {
    const x0 = w[0] - r, y0 = w[1] - r, x1 = w[0] + w[2] + r, y1 = w[1] + w[3] + r;
    for (let cy = Math.max(0, Math.floor(y0 / GS)); cy <= Math.min(ny - 1, Math.floor(y1 / GS)); cy++)
      for (let cx = Math.max(0, Math.floor(x0 / GS)); cx <= Math.min(nx - 1, Math.floor(x1 / GS)); cx++)
        cells[cy * nx + cx].push(x0, y0, x1, y1);
  }
  return buckets[r] = { nx, ny, cells, r };
}
function init(st) {
  W = st.width || 1200; H = st.height || 720; walls = st.walls || [];
  BW = (W >> 1) + 1;
  BL = new Uint8Array(BW * ((H >> 1) + 1)); BL2 = new Uint8Array(BL.length);
  mark(BL, 15.3); mark(BL2, 17.6);
  GW = Math.floor(W / CELL) + 2; GH = Math.floor(H / CELL) + 2;
  GRID = new Uint8Array(GW * GH).fill(1);
  for (let j = 1; j < GH - 1; j++) for (let i = 1; i < GW - 1; i++)
    GRID[j * GW + i] = BL2[(((j - 1) * CELL + 5) >> 1) * BW + (((i - 1) * CELL + 5) >> 1)];
  DM = new Int32Array(GW * GH); DG = new Int32Array(GW * GH); QU = new Int32Array(GW * GH * 4);
  inited = true;
}
const blockedAt = (x, y) => BL[((y + 1) >> 1) * BW + ((x + 1) >> 1)];

// ---------- 射线与弹道 ----------
let RT = 0, RN = 0, RC = null, RI = 0;
function cast(B, x, y, dx, dy, maxd) {
  if (dx === 0) dx = 1e-9; if (dy === 0) dy = 1e-9;
  const r = B.r, ix = 1 / dx, iy = 1 / dy, nx = B.nx, ny = B.ny, cells = B.cells;
  let best = maxd, axis = -1; RC = null;
  let t = ((dx > 0 ? W - r : r) - x) * ix; if (t < best) { best = t < 0 ? 0 : t; axis = 0; }
  t = ((dy > 0 ? H - r : r) - y) * iy; if (t < best) { best = t < 0 ? 0 : t; axis = 1; }
  let cx = (x / GS) | 0, cy = (y / GS) | 0;
  if (cx < 0) cx = 0; else if (cx >= nx) cx = nx - 1; if (cy < 0) cy = 0; else if (cy >= ny) cy = ny - 1;
  const sx = dx > 0 ? 1 : -1, sy = dy > 0 ? 1 : -1;
  let tx = ((dx > 0 ? cx + 1 : cx) * GS - x) * ix, ty = ((dy > 0 ? cy + 1 : cy) * GS - y) * iy;
  const ddx = GS * abs(ix), ddy = GS * abs(iy);
  while (true) {
    const c = cells[cy * nx + cx], n = c.length;
    for (let i = 0; i < n; i += 4) {
      let a, b, u, v;
      if (dx > 0) { a = (c[i] - x) * ix; b = (c[i + 2] - x) * ix; } else { a = (c[i + 2] - x) * ix; b = (c[i] - x) * ix; }
      if (a >= best || b < 0) continue;
      if (dy > 0) { u = (c[i + 1] - y) * iy; v = (c[i + 3] - y) * iy; } else { u = (c[i + 3] - y) * iy; v = (c[i + 1] - y) * iy; }
      if (u >= best || v < 0 || u > b || a > v) continue;
      if (a > u) { if (a >= 0) { best = a; axis = 0; RC = c; RI = i; } } else if (u >= 0) { best = u; axis = 1; RC = c; RI = i; }
    }
    const ex = tx < ty ? tx : ty;
    if (best <= ex) break;
    if (tx < ty) { cx += sx; tx += ddx; if (cx < 0 || cx >= nx) break; } else { cy += sy; ty += ddy; if (cy < 0 || cy >= ny) break; }
  }
  RT = best; RN = axis;
  return best;
}
function los(x0, y0, x1, y1, slack) {
  const dx = x1 - x0, dy = y1 - y0, d = sqrt(dx * dx + dy * dy);
  if (d < 1) return true;
  return cast(getBuckets(0), x0, y0, dx / d, dy / d, d) >= d - (slack || 0) - 0.01;
}
// 输出半帧间隔的点；first 为首点距起点的路程。返回首次反弹后的点序号
function trace(B, x, y, dx, dy, first, step, n, ox, oy, off) {
  let D = cast(B, x, y, dx, dy, 1e9), ax = RN, s = first, fb = 1e9, guard = 0;
  for (let k = 0; k < n; k++) {
    while (s > D && guard < 200) {
      guard++;
      const q = D > 0.02 ? D - 0.02 : 0;
      x += dx * q; y += dy * q; s -= D;
      if (ax === 0) dx = -dx; else dy = -dy;
      if (fb > k) fb = k;
      D = cast(B, x, y, dx, dy, 1e9); ax = RN;
    }
    ox[off + k] = x + dx * s; oy[off + k] = y + dy * s;
    s += step;
  }
  return fb;
}

function inWall(B, x, y) {
  if (x < 0 || y < 0 || x > W || y > H) return true;
  const c = B.cells[Math.min(B.ny - 1, (y / GS) | 0) * B.nx + Math.min(B.nx - 1, (x / GS) | 0)];
  for (let i = 0; i < c.length; i += 4) if (x >= c[i] && x <= c[i + 2] && y >= c[i + 1] && y <= c[i + 3]) return true;
  return false;
}
// 擦墙角时反弹方向有歧义：找出最早一次歧义点，返回 {x,y,dx,dy,s} 或 null（s 为自起点的路程）
function ambiguity(r, x, y, dx, dy, maxs) {
  const B = getBuckets(r), B2 = getBuckets(r + 2); let s = 0;
  for (let g = 0; g < 12 && s < maxs; g++) {
    const D = cast(B, x, y, dx, dy, 1e9), ax = RN, c = RC, i = RI, hx = x + dx * D, hy = y + dy * D;
    const D2 = cast(B2, x, y, dx, dy, 1e9), nn = ax === 0 ? abs(dx) : abs(dy);
    if (D2 > 0.5 && D - D2 > 2.2 / (nn + 0.02) + 6) return { x: x + dx * D2, y: y + dy * D2, dx, dy, s: s + D2, ax: -1 };
    if (c) {
      let bad = false;
      if (ax === 0) { const u = hy - c[i + 1], v = c[i + 3] - hy, ix = hx + (dx > 0 ? 2 : -2); if (u < 3.9) bad = !inWall(B, ix, c[i + 1] - 1.5); else if (v < 3.9) bad = !inWall(B, ix, c[i + 3] + 1.5); }
      else { const u = hx - c[i], v = c[i + 2] - hx, iy = hy + (dy > 0 ? 2 : -2); if (u < 3.9) bad = !inWall(B, c[i] - 1.5, iy); else if (v < 3.9) bad = !inWall(B, c[i + 2] + 1.5, iy); }
      if (bad) { const q = Math.max(0, D - 1); return { x: x + dx * q, y: y + dy * q, dx, dy, s: s + q, ax }; }
    }
    const q = D > 0.02 ? D - 0.02 : 0; x += dx * q; y += dy * q; s += D; if (ax === 0) dx = -dx; else dy = -dy;
  }
  return null;
}
// 歧义分支：产生其余两三种反弹方向的弹道；emit(k0, np) 时点已写入 AX/AY
const AX = new Float32Array(120), AY = new Float32Array(120);
function branches(r, x, y, dx, dy, first, step, np, emit) {
  const a = ambiguity(r, x, y, dx, dy, Math.min(np, 50) * step);
  if (!a) return;
  let k0 = Math.ceil((a.s - first) / step); if (k0 < 0) k0 = 0; if (k0 >= np) return;
  const lead = first + k0 * step - a.s, B = getBuckets(r);
  for (let z = 0; z < 4; z++) {
    if (z === 3 && a.ax < 0) break;            // 原弹道本身已计入
    if ((z === 1 && a.ax === 0) || (z === 2 && a.ax === 1)) continue;
    const ux = z === 3 || z === 2 ? a.dx : -a.dx, uy = z === 3 || z === 1 ? a.dy : -a.dy;
    if (z === 3) continue;
    trace(B, a.x, a.y, ux, uy, lead, step, np - k0, AX, AY, 0);
    emit(k0, np - k0);
  }
}

// ---------- 威胁点 ----------
const HZ = CFG.HZ, MAXB = 90, PTS = HZ * 2 + 12;
const TBX = new Float32Array(MAXB * 100), TBY = new Float32Array(MAXB * 100);
const THM = 120; // 每帧最多威胁点
function mkThreat(h) { return { h, n: new Int32Array(h + 2), x: new Float32Array((h + 2) * THM), y: new Float32Array((h + 2) * THM), r: new Float32Array((h + 2) * THM), any: 0, first: 99 }; }
const ME = mkThreat(HZ), OWN = mkThreat(HZ), ENT = [];
let bl = []; // 当前子弹的推演信息
function traceBullets(bs) {
  bl = [];
  const n = Math.min(MAXB, bs.length), L = Math.max(HZ, CFG.ET);
  for (let i = 0; i < n; i++) {
    const b = bs[i], sp = sqrt(b.vx * b.vx + b.vy * b.vy) || 19, fr = Math.min(L, b.life === undefined ? 100 : b.life), np = fr * 2;
    const r = b.radius || 0, off = i * 100;
    const fb = trace(getBuckets(r ? r : 0), b.x, b.y, b.vx / sp, b.vy / sp, sp / 2, sp / 2, np, TBX, TBY, off);
    bl.push({ off, np, fb, owner: b.owner, bounced: b.bounced, r });
  }
}
function addPts(T, px, py, off, np, from, x, y, sp, rr, t0) {
  for (let k = from; k < np; k++) {
    const t = t0 + (k >> 1); if (t > T.h) break;
    const re = sp * t + rr + 9, dx = px[off + k] - x, dy = py[off + k] - y;
    if (dx < re && dx > -re && dy < re && dy > -re) {
      const c = T.n[t]; if (c >= THM) continue;
      const j = t * THM + c; T.x[j] = px[off + k]; T.y[j] = py[off + k]; T.r[j] = rr; T.n[t] = c + 1; T.any++;
      if (t < T.first) T.first = t;
    }
  }
}
function addBranches(T, bs, id, x, y, sp, margin) {
  const n = Math.min(MAXB, bs.length);
  for (let i = 0; i < n; i++) {
    const b = bs[i], v = sqrt(b.vx * b.vx + b.vy * b.vy) || 19, r = b.radius || 0, np = Math.min(HZ, b.life === undefined ? 100 : b.life) * 2;
    if (abs(b.x - x) > 520 || abs(b.y - y) > 520) continue;
    branches(r, b.x, b.y, b.vx / v, b.vy / v, v / 2, v / 2, np, (k0, m) => { for (let k = 0; k < m; k++) addPts(T, AX, AY, k, 1, 0, x, y, sp, 16 + r + margin, 1 + ((k0 + k) >> 1)); });
  }
}
function buildThreat(T, id, x, y, sp, margin) {
  T.n.fill(0); T.any = 0; T.first = 99;
  for (const b of bl) {
    let from = 0;
    if (b.owner === id && !b.bounced) from = b.fb;
    if (from < b.np) addPts(T, TBX, TBY, b.off, b.np, from, x, y, sp, 16 + b.r + margin, 1);
  }
}

// ---------- 可躲避性表：lat[φ][T] 为 T 帧内能获得的横向位移 ----------
const LAT = [];
for (let p = 0; p <= 16; p++) { const a = []; let s = 0; for (let t = 0; t <= 40; t++) { a.push(s); s += 4 * sin(Math.min(PI / 2, p / 16 * PI / 2 + TR * (t + 1))); } LAT.push(a); }

// ---------- 自身推演 ----------
// 机动计划 = 若干段 [帧数, move, 模式, turn]，模式：0 固定转向 1 瞄准最近敌人 2 侧身 3 沿路径 4 转向最佳射角 5 倒车沿路径
let S = null, SP = 4, near = [], enemyInfo = [], EN0 = null, WAYS = [], BESTA = null;
const PX = new Float32Array(HZ + 2), PY = new Float32Array(HZ + 2), PH = new Float32Array(HZ + 2);
let RDEATH = 0, RSOFT = 0, FM = 0, FT = 0, ODEATH = 0;
function blockedByTank(nx, ny, x, y) {
  for (let i = 0; i < near.length; i++) {
    const e = near[i], a = e.x - nx, b = e.y - ny, d = a * a + b * b;
    if (d < 1024) { const c = e.x - x, f = e.y - y; if (d < c * c + f * f) return true; }
  }
  return false;
}
function simPlan(pl, own) {
  let x = S.x, y = S.y, h = S.heading, death = HZ + 1, od = HZ + 1, soft = 0, si = 0, left = pl[0], cm = pl[1], mode = pl[2], ct = pl[3], wi = 0;
  const T = ME, tn = T.n, useT = T.any > 0, anyOwn = own && OWN.any > 0, nb = near.length > 0, L = pl.length, OM = OWN.n;
  for (let t = 1; t <= HZ; t++) {
    if (left <= 0 && si + 4 < L) { si += 4; left = pl[si]; cm = pl[si + 1]; mode = pl[si + 2]; ct = pl[si + 3]; }
    left--;
    let m = cm;
    if (mode !== 0) {
      let o = 0;
      if (mode === 3 || mode === 5) {
        if (WAYS.length) {
          let w = WAYS[wi], dx = w[0] - x, dy = w[1] - y;
          while (dx * dx + dy * dy < 300 && wi < WAYS.length - 1) { w = WAYS[++wi]; dx = w[0] - x; dy = w[1] - y; }
          if (dx * dx + dy * dy < 64) { m = 0; o = 0; }
          else { o = wrap(atan2(dy, dx) - h + (mode === 5 ? PI : 0)); const q = abs(o); m = q < 0.75 ? 1 : q < 1.2 ? 0.4 : 0; if (mode === 5) m = -m; }
        } else m = 0;
      } else if (mode === 4 && BESTA !== null) o = wrap(BESTA - h);
      else {
        const k = t < EN0.pn ? t : EN0.pn; o = wrap(atan2(EN0.py[k] - y, EN0.px[k] - x) - h);
        if (mode === 2) o = o > 0 ? o - PI / 2 : o + PI / 2;
      }
      ct = o > TR ? 1 : o < -TR ? -1 : o / TR;
    }
    if (t === 1) { FM = m; FT = ct; }
    if (ct !== 0) h += ct * TR;
    if (m !== 0) {
      let nx = x + cos(h) * m * SP, ny = y + sin(h) * m * SP;
      if (BL[((ny + 1) >> 1) * BW + ((nx + 1) >> 1)] || (nb && blockedByTank(nx, ny, x, y))) {
        if (!BL[((y + 1) >> 1) * BW + ((nx + 1) >> 1)] && !(nb && blockedByTank(nx, y, x, y))) ny = y;
        else if (!BL[((ny + 1) >> 1) * BW + ((x + 1) >> 1)] && !(nb && blockedByTank(x, ny, x, y))) nx = x;
        else { nx = x; ny = y; }
      }
      x = nx; y = ny;
    }
    PX[t] = x; PY[t] = y; PH[t] = h;
    if (useT) {
      const c = tn[t];
      if (c) for (let j = t * THM, e = j + c; j < e; j++) {
        const dx = T.x[j] - x, dy = T.y[j] - y, d = dx * dx + dy * dy, r = T.r[j];
        if (d < r * r) { death = t; break; }
        if (d < (r + 5) * (r + 5)) soft++;
      }
    }
    if (anyOwn && od > HZ && death > HZ) {
      const c = OM[t];
      if (c) for (let j = t * THM, e = j + c; j < e; j++) {
        const dx = OWN.x[j] - x, dy = OWN.y[j] - y, d = dx * dx + dy * dy, r = OWN.r[j];
        if (d < r * r) { od = t; break; }
        if (d < (r + 5) * (r + 5)) soft++;
      }
    }
    if (death <= HZ) break;
  }
  RDEATH = death; RSOFT = soft; ODEATH = od;
}
const DISC = []; for (let t = 0; t < 50; t++) DISC.push(Math.pow(CFG.DSC, t));
// ---------- 对决模型：双方按「转到位 + 冷却好 + 有视线」依次开火，按命中先后算胜负概率 ----------
let NEV = 0, WINB = 0, RL = 11, WIDE = 0, LAMB = 1.15;
const wideOf = p => p === 'big' ? 9 : p === 'spread' ? 9 : 0, reloadOf = p => p === 'rapid' ? 3 : 11;
const EVT = new Float32Array(300), EVQ = new Float32Array(300), EVW = new Int8Array(300);
function killProb(ph, ft, wide) {
  const l = -wide + LAT[(ph / (PI / 2) * 16 + 0.5) | 0][ft < 0 ? 0 : ft > 39 ? 39 : ft | 0];
  return l < 15 ? 1 : l > 42 ? CFG.BASEQ : Math.max(CFG.BASEQ, 1 - (l - 15) / 27);
}
function duelRun(sc, fireNowV) {
  NEV = 0; let myc = Math.max(0, (S.cooldown || 0) - 1), used = false;
  const lim = Math.min(CFG.DH, RDEATH - 1), nE = enemyInfo.length;
  for (let i = 0; i < nE; i++) enemyInfo[i].fc = Math.max(0, enemyInfo[i].cd - 1);
  if (fireNowV > 0) { EVT[0] = 1 + now0.ft; EVQ[0] = fireNowV; EVW[0] = 1; NEV = 1; myc = 1 + RL; }
  for (let t = 1; t <= lim; t += 2) {
    const x = PX[t], y = PY[t], h = PH[t];
    if (!used && BESTA !== null && myc < t && t >= best.n && t < best.n + 8 && best.n > 0 && abs(wrap(h - BESTA)) < 0.05) { used = true; EVT[NEV] = t + 8; EVQ[NEV] = best.v * CFG.WHIT * DISC[t]; EVW[NEV++] = 1; myc = t + RL; }
    for (let i = 0; i < nE; i++) {
      const e = enemyInfo[i], k = t < e.pn ? t : e.pn, ex = sc ? e.qx[k] : e.px[k], ey = sc ? e.qy[k] : e.py[k];
      const dx = x - ex, dy = y - ey; if (dx > 560 || dx < -560 || dy > 560 || dy < -560) continue;
      if (e.fc >= t && myc >= t) continue;
      const d = sqrt(dx * dx + dy * dy), br = atan2(dy, dx), off = abs(wrap(br - e.h));
      let er = e.fc < t && off <= (t + 0.5) * TR, mr = t > 1 && myc < t && abs(wrap(br + PI - h)) < 0.05 + 13 / d;
      if (!er && !mr) continue;
      if (!los(x, y, ex, ey, 14)) continue;
      if (mr && cast(getBuckets(0), x, y, cos(h), sin(h), d) < d - 20) { mr = false; if (!er) continue; }
      const ft = (d - 34) / 19;
      if (er) {
        let ph = abs(wrap(h - br)); if (ph > PI / 2) ph = PI - ph;
        EVT[NEV] = t + ft; EVQ[NEV] = killProb(ph, ft, e.wide) * CFG.EAIM * DISC[t]; EVW[NEV++] = 0; e.fc = t + e.rl;
      }
      if (mr) {
        let ph = off - t * TR; if (ph < 0) ph = 0; if (ph > PI / 2) ph = PI - ph; if (ph < 0) ph = 0;
        EVT[NEV] = t + ft + 0.1; EVQ[NEV] = killProb(ph, ft, WIDE) * DISC[t] * e.w * CFG.WHIT; EVW[NEV++] = 1; myc = t + RL;
      }
    }
  }
  WINB = 0;
  if (!NEV) return 0;
  for (let i = 1; i < NEV; i++) { const a = EVT[i], b = EVQ[i], c = EVW[i]; let j = i - 1; while (j >= 0 && EVT[j] > a) { EVT[j + 1] = EVT[j]; EVQ[j + 1] = EVQ[j]; EVW[j + 1] = EVW[j]; j--; } EVT[j + 1] = a; EVQ[j + 1] = b; EVW[j + 1] = c; }
  let live = 1, v = 0; const solo = nE === 1;
  for (let i = 0; i < NEV; i++) {
    if (EVW[i]) { v += live * EVQ[i] * (solo ? 1 : CFG.FFAW); if (solo) { if (EVT[i] < RDEATH) WINB += live * EVQ[i]; live *= 1 - EVQ[i]; } }
    else { v -= live * EVQ[i] * LAMB; live *= 1 - EVQ[i]; }
  }
  return v;
}

// ---------- 敌人轨迹采样 ----------
const NT = CFG.NT, ET = CFG.ET;
const track = {}; let TICK = 0;
function updateTracks(st) {
  for (const e of st.enemies) {
    let k = track[e.id];
    if (!k) k = track[e.id] = { x: e.x, y: e.y, h: e.heading, m: 0, t: 0, seen: 0, hist: [], err: [6, 6, 6, 6], tx: new Float32Array(NT * (ET + 1)), ty: new Float32Array(NT * (ET + 1)), w: new Float32Array(NT), bx: new Float32Array((ET + 1) * 4), stamp: new Int32Array(NT), th: mkThreat(ET), die: new Int32Array(NT), W: 1 };
    else {
      const dx = e.x - k.x, dy = e.y - k.y, dh = wrap(e.heading - k.h);
      const sp = e.power === 'boost' ? 6 : 4;
      k.m = clamp((dx * cos(e.heading) + dy * sin(e.heading)) / sp, -1, 1);
      if (abs(k.m) > 0.85) k.m = k.m > 0 ? 1 : -1;
      k.t = clamp(dh / TR, -1, 1);
      // 检验 10 帧前的各预测器
      while (k.hist.length && k.hist[0][8] < st.tick - 10) k.hist.shift();
      if (k.hist.length && k.hist[0][8] === st.tick - 10) {
        const o = k.hist.shift();
        for (let i = 0; i < 4; i++) k.err[i] = k.err[i] * 0.93 + 0.07 * Math.min(40, sqrt((o[i * 2] - e.x) * (o[i * 2] - e.x) + (o[i * 2 + 1] - e.y) * (o[i * 2 + 1] - e.y)));
      }
    }
    k.x = e.x; k.y = e.y; k.h = e.heading; k.seen = st.tick; k.cd = e.cooldown;
  }
}
function sampleEnemy(e, k, me) {
  const sp = e.power === 'boost' ? 6 : 4, tx = k.tx, ty = k.ty, n1 = ET + 1;
  buildThreat(k.th, e.id, e.x, e.y, sp, -1);
  const T = k.th, bx = k.bx;
  for (let t = 0; t <= ET; t++) { bx[t * 4] = 1e9; bx[t * 4 + 1] = 1e9; bx[t * 4 + 2] = -1e9; bx[t * 4 + 3] = -1e9; }
  let sumw = 0;
  for (let q = 0; q < NT; q++) {
    let x = e.x, y = e.y, h = e.heading, m = k.m, tn = 0, left = 99, w = 1, mode = q, die = 999;
    if (q === 0) { tn = k.t; left = 7; w = 1.2 + 5 * Math.exp(-k.err[0] / 9); }
    else if (q === 1) w = 1.2 + 5 * Math.exp(-k.err[1] / 9);
    else if (q === 2) { m = 0; w = 1.5 + 5 * Math.exp(-k.err[2] / 9); }
    else if (q === 3) w = 1 + 5 * Math.exp(-k.err[3] / 9);
    else if (q === 4) m = 1; else if (q === 5) m = -1;
    else { const u = rnd(); m = u < 0.4 ? 1 : u < 0.8 ? -1 : k.m; const v = rnd(); tn = v < 0.35 ? 1 : v < 0.7 ? -1 : v < 0.85 ? 0 : k.t; left = 2 + ((rnd() * 12) | 0); }
    const o = q * n1; tx[o] = x; ty[o] = y;
    for (let t = 1; t <= ET; t++) {
      if (mode === 3) tn = clamp(wrap(atan2(me.y - y, me.x - x) - h) / TR, -1, 1);
      else if (left-- <= 0) {
        if (mode === 0) { tn = 0; left = 99; }
        else { const u = rnd(); m = u < 0.45 ? 1 : u < 0.9 ? -1 : 0; const v = rnd(); tn = v < 0.33 ? 1 : v < 0.66 ? -1 : 0; left = 2 + ((rnd() * 12) | 0); }
      }
      if (tn !== 0) h += tn * TR;
      if (m !== 0) {
        const nx = x + cos(h) * m * sp, ny = y + sin(h) * m * sp;
        if (!BL[((ny + 1) >> 1) * BW + ((nx + 1) >> 1)]) { x = nx; y = ny; }
        else if (!BL[((y + 1) >> 1) * BW + ((nx + 1) >> 1)]) x = nx;
        else if (!BL[((ny + 1) >> 1) * BW + ((x + 1) >> 1)]) y = ny;
      }
      tx[o + t] = x; ty[o + t] = y;
      const b = t * 4;
      if (x < bx[b]) bx[b] = x; if (y < bx[b + 1]) bx[b + 1] = y; if (x > bx[b + 2]) bx[b + 2] = x; if (y > bx[b + 3]) bx[b + 3] = y;
      const c = T.n[t];
      if (c && die > ET) for (let j = t * THM, z = j + c; j < z; j++) { const dx = T.x[j] - x, dy = T.y[j] - y, r = T.r[j]; if (dx * dx + dy * dy < r * r) { die = t; break; } }
    }
    if (die < 999) w *= 0.15;
    k.die[q] = die; k.w[q] = w; sumw += w;
  }
  for (let q = 0; q < NT; q++) k.w[q] /= sumw;
  const h10 = []; for (let i = 0; i < 4; i++) h10.push(tx[i * n1 + 10], ty[i * n1 + 10]);
  h10.push(TICK);
  k.hist.push(h10);
}

// ---------- 射击评估 ----------
let Q0 = 24, stampId = 1, targets = [];       // Q0：开火后下一状态中子弹距车心的距离（在线校准）
const SX = new Float32Array(200), SY = new Float32Array(200);
let SELFHIT = 0, HITT = 0;
function shotValue(ox, oy, ang, delay, me, power) {
  stampId++;
  let val = 0, tw = 0, tq = 0; SELFHIT = 0;
  const br = power === 'big' ? 10 : 0, B = getBuckets(br), hr = 16 + br, hr2 = (hr - 0.6) * (hr - 0.6);
  const cnt = power === 'spread' ? 3 : 1;
  for (let c = 0; c < cnt; c++) {
    const a = cnt === 3 ? ang + (c - 1) * 0.2 : ang, dx = cos(a), dy = sin(a);
    if (cast(B, ox, oy, dx, dy, 60) < 32) { SELFHIT = Math.max(SELFHIT, 0.9); continue; }
    const t0 = delay + 1, np = (ET - t0) * 2; if (np <= 0) return 0;
    const fb = trace(B, ox, oy, dx, dy, Q0, 9.5, np + 1, SX, SY, 0);
    // 自伤粗估（之前已命中的部分不计）
    let ks = 999;
    for (let k = fb; k <= np; k++) { const u = SX[k] - ox, v = SY[k] - oy; if (u * u + v * v < 28 * 28) { SELFHIT = Math.max(SELFHIT, k < 14 ? 0.9 : k < 30 ? 0.5 : 0.25); ks = k; break; } }
    for (let i = 0; i < targets.length; i++) {
      const g = targets[i], bx = g.bx, tx = g.tx, ty = g.ty, st = g.stamp, w = g.w, gw = g.W, die = g.die;
      let got = 0;
      for (let k = 0; k <= np; k++) {
        const t = t0 + ((k + 1) >> 1); if (t > ET) break;
        const X = SX[k], Y = SY[k], b = t * 4;
        if (X < bx[b] - hr || Y < bx[b + 1] - hr || X > bx[b + 2] + hr || Y > bx[b + 3] + hr) continue;
        for (let q = 0, o = t; q < NT; q++, o += ET + 1) {
          if (st[q] === stampId) continue;
          const u = tx[o] - X, v = ty[o] - Y;
          if (u * u + v * v < hr2 && die[q] > t) { st[q] = stampId; got += k < ks ? w[q] : w[q] * 0.4; tw += w[q]; tq += w[q] * (t - delay); }
        }
      }
      val += got * gw;
    }
  }
  HITT = tw > 0 ? tq / tw : 9;
  return val;
}
let cache = [], uni = 0, best = null, now0 = null;
function evalAngle(a, me, cd, ox, oy) {
  const df = wrap(a - me.heading), n = Math.max(Math.ceil(abs(df) / TR - 1e-6) - 1, cd > 1 ? cd - 1 : 0, 0);
  if (n > 24) return null;
  let v = shotValue(ox, oy, a, n, me, me.power);
  v *= 1 - SELFHIT * (1 - Math.min(1, v));
  return { a: wrap(a), n, v, ft: HITT, s: v * Math.pow(CFG.GAMMA, n), df };
}
function searchShots(me, cd) {
  const list = [];
  const push = a => { const r = evalAngle(a, me, cd, me.x, me.y); if (r) list.push(r); };
  const n1 = ET + 1, B = getBuckets(0);
  for (const g of targets) {
    const e = g.e, d0 = sqrt((e.x - me.x) * (e.x - me.x) + (e.y - me.y) * (e.y - me.y));
    const br = atan2(e.y - me.y, e.x - me.x), dl = Math.max(Math.ceil(abs(wrap(br - me.heading)) / TR) - 1, cd - 1, 0);
    let last = 99;
    for (let q = 0; q < 14; q++) {
      const o = q * n1; let t = Math.min(ET, dl + 1), ok = false, ax = 0, ay = 0;
      for (; t <= ET; t++) { ax = g.tx[o + t] - me.x; ay = g.ty[o + t] - me.y; if (ax * ax + ay * ay <= Math.pow(Q0 + 10 + 19 * (t - dl - 1), 2)) { ok = true; break; } }
      if (!ok) continue;
      const d = sqrt(ax * ax + ay * ay); if (d < 1) continue;
      if (cast(B, me.x, me.y, ax / d, ay / d, d) < d - 17) continue;
      const a = atan2(ay, ax); if (abs(a - last) < 6 / d) continue; last = a;
      push(a);
    }
  }
  for (const c of cache) push(c);
  uni = (uni + 0.6180339887) % 1;
  const U = CFG.UNI; for (let i = 0; i < U; i++) push((i + uni) / U * 2 * PI);
  // 本帧即可打出的角度多看几个
  if (cd <= 1) for (let i = -2; i <= 2; i++) push(me.heading + i * 0.08);
  list.sort((a, b) => b.s - a.s);
  const top = list.slice(0, 3);
  for (const c of top) if (c.v > 0.02) { push(c.a + 0.025); push(c.a - 0.025); push(c.a + 0.05); push(c.a - 0.05); }
  list.sort((a, b) => b.s - a.s);
  best = list[0] && list[0].v > 0.03 ? list[0] : null;
  now0 = null;
  if (cd <= 1) for (const c of list) if (c.n === 0 && c.v > 0.03 && (!now0 || c.v > now0.v)) now0 = c;
  cache = list.slice(0, 4).filter(c => c.v > 0.02).map(c => c.a);
}

// ---------- 寻路 ----------
let DM, DG, QU, path = [], pathTick = -99, goalInfo = null, stuck = 0, lastPos = null, lastMove = 0, detour = 0, detourA = null;
function cellOf(x, y) {
  let i = clamp(Math.floor(x / CELL) + 1, 1, GW - 2), j = clamp(Math.floor(y / CELL) + 1, 1, GH - 2);
  if (!GRID[j * GW + i]) return j * GW + i;
  let b = -1, bd = 1e9;
  for (let r = 1; r <= 4 && b < 0; r++) for (let v = -r; v <= r; v++) for (let u = -r; u <= r; u++) {
    const a = i + u, c = j + v; if (a < 1 || c < 1 || a > GW - 2 || c > GH - 2 || GRID[c * GW + a]) continue;
    const dx = (a - 1) * CELL + 5 - x, dy = (c - 1) * CELL + 5 - y, d = dx * dx + dy * dy; if (d < bd) { bd = d; b = c * GW + a; }
  }
  return b;
}
const cxOf = c => (c % GW - 1) * CELL + 5, cyOf = c => (((c / GW) | 0) - 1) * CELL + 5;
function flood(src, DM) {
  DM.fill(1e9); DM[src] = 0; let h = 0, t = 0, L = QU.length; QU[t++] = src;
  while (h !== t) {
    const c = QU[h++]; if (h === L) h = 0;
    const d = DM[c], a = d + 10, b = d + 14;
    const E = GRID[c + 1], O = GRID[c - 1], S_ = GRID[c + GW], N = GRID[c - GW];
    if (!E && DM[c + 1] > a) { DM[c + 1] = a; QU[t++] = c + 1; if (t === L) t = 0; }
    if (!O && DM[c - 1] > a) { DM[c - 1] = a; QU[t++] = c - 1; if (t === L) t = 0; }
    if (!S_ && DM[c + GW] > a) { DM[c + GW] = a; QU[t++] = c + GW; if (t === L) t = 0; }
    if (!N && DM[c - GW] > a) { DM[c - GW] = a; QU[t++] = c - GW; if (t === L) t = 0; }
    if (!E && !S_ && !GRID[c + GW + 1] && DM[c + GW + 1] > b) { DM[c + GW + 1] = b; QU[t++] = c + GW + 1; if (t === L) t = 0; }
    if (!E && !N && !GRID[c - GW + 1] && DM[c - GW + 1] > b) { DM[c - GW + 1] = b; QU[t++] = c - GW + 1; if (t === L) t = 0; }
    if (!O && !S_ && !GRID[c + GW - 1] && DM[c + GW - 1] > b) { DM[c + GW - 1] = b; QU[t++] = c + GW - 1; if (t === L) t = 0; }
    if (!O && !N && !GRID[c - GW - 1] && DM[c - GW - 1] > b) { DM[c - GW - 1] = b; QU[t++] = c - GW - 1; if (t === L) t = 0; }
  }
}
function backtrack(goal) {
  const p = [[cxOf(goal), cyOf(goal)]]; let c = goal, g = 0;
  while (DM[c] > 0 && g++ < 2000) {
    let b = c, bd = DM[c];
    for (const o of [1, -1, GW, -GW, GW + 1, GW - 1, -GW + 1, -GW - 1]) if (DM[c + o] + ((o === 1 || o === -1 || o === GW || o === -GW) ? 0 : 4) < bd) { bd = DM[c + o]; b = c + o; }
    if (b === c) break; c = b; p.push([cxOf(c), cyOf(c)]);
  }
  p.reverse(); return p;
}
function lineClear(x0, y0, x1, y1) {
  const dx = x1 - x0, dy = y1 - y0, n = Math.ceil(sqrt(dx * dx + dy * dy) / 5);
  for (let i = 2; i <= n; i++) if (BL2[((y0 + dy * i / n + 1) >> 1) * BW + ((x0 + dx * i / n + 1) >> 1)]) return false;
  return true;
}
const ITEMV = { spread: 260, rapid: 330, shield: 480, big: 260, boost: 160 };
function planGoal(st) {
  const me = st.self, E = st.enemies;
  const src = cellOf(me.x, me.y); if (src < 0) { path = []; return; }
  flood(src, DM);
  // 目标：路径距离最近者优先
  let tgt = null, bd = 1e18;
  for (const e of E) {
    const c = cellOf(e.x, e.y), pd = c >= 0 && DM[c] < 1e9 ? DM[c] : 3000;
    const d = pd + (e.power === 'shield' ? 150 : 0) + (goalInfo && goalInfo.id === e.id ? -80 : 0);
    if (d < bd) { bd = d; tgt = e; }
  }
  let goal = -1, gc = 1e18;
  // 道具
  if (st.items && st.items.length && (!me.power || me.power === 'boost')) for (const it of st.items) {
    const c = cellOf(it.x, it.y); if (c < 0 || DM[c] >= 1e9) continue;
    const v = (ITEMV[it.type] || 200) - DM[c] * 0.8;
    let ed = 1e9; for (const e of E) ed = Math.min(ed, sqrt((e.x - it.x) * (e.x - it.x) + (e.y - it.y) * (e.y - it.y)));
    if (v > 0 && ed > 90 && -v - 400 < gc) { gc = -v - 400; goal = c; }
  }
  if (goal < 0) {
    const multi = E.length > 1, tx = tgt.x, ty = tgt.y, B0 = getBuckets(0);
    for (let j = 1; j < GH - 1; j += 3) for (let i = 1; i < GW - 1; i += 3) {
      const c = j * GW + i, dm = DM[c]; if (dm > 3000) continue;
      const x = cxOf(c), y = cyOf(c), dx = tx - x, dy = ty - y, d = sqrt(dx * dx + dy * dy) || 1;
      let cost = dm * 0.35;
      if (cost > gc) continue;
      if (d < CFG.DMIN) cost += (CFG.DMIN - d) * 4;
      if (d > CFG.DPREF) cost += (d - CFG.DPREF) * 0.5;
      if (cost + 0 > gc) continue;
      if (cast(B0, x, y, dx / d, dy / d, d) < d - 6) cost += CFG.NOLOS + d * 0.25;
      if (multi) for (const e of E) {
        if (e === tgt) continue; const u = e.x - x, v = e.y - y, q = sqrt(u * u + v * v) || 1;
        if (q < 230) cost += (230 - q) * 1.5;
        if (q < 520 && cost < gc && cast(B0, x, y, u / q, v / q, q) >= q - 6) cost += 90;
      }
      if (cost < gc) { gc = cost; goal = c; }
    }
  }
  goalInfo = { id: tgt.id, dist: bd };
  path = goal >= 0 && DM[goal] < 1e9 ? backtrack(goal) : [];
  if (path.length) flood(goal, DG); else DG.fill(0);
}
// 由路径生成平滑路点
function makeWays(me) {
  WAYS = [];
  if (!path.length) return;
  let x = me.x, y = me.y, i = 0, bd = 1e9;
  for (let k = 0; k < Math.min(path.length, 30); k++) { const dx = path[k][0] - x, dy = path[k][1] - y, d = dx * dx + dy * dy; if (d < bd) { bd = d; i = k; } }
  if (i > 0) path.splice(0, i);
  i = 0;
  while (i < path.length - 1 && WAYS.length < 6) {
    let j = Math.min(path.length - 1, i + 36);
    while (j > i + 2 && !lineClear(x, y, path[j][0], path[j][1])) j -= 2;
    if (j <= i) j = i + 1;
    WAYS.push(path[j]); x = path[j][0]; y = path[j][1]; i = j;
  }
  if (!WAYS.length) WAYS.push(path[path.length - 1]);
}
function dgAt(x, y) {
  const c = (((y / CELL) | 0) + 1) * GW + ((x / CELL) | 0) + 1; let v = DG[c];
  if (v >= 1e9) { v = Math.min(DG[c + 1], DG[c - 1], DG[c + GW], DG[c - GW], DG[c + GW + 1], DG[c + GW - 1], DG[c - GW + 1], DG[c - GW - 1]) + 10; if (v >= 1e9) v = 4000; }
  return v;
}

// ---------- 主函数 ----------
let prev = null, inc = null, WSS = 100, lastFight = 0;
function calibrate(st) {
  // 从刚出现的子弹学习枪口位置
  if (!prev) return;
  const tanks = [st.self].concat(st.enemies);
  for (const b of st.bullets) {
    if (b.bounced || b.life === undefined || b.life < 98) continue;
    for (const t of tanks) if (t.id === b.owner && t.cooldown >= 10) {
      const p = prev[t.id]; if (!p || p > 1) continue;
      const dx = b.x - t.x, dy = b.y - t.y, f = dx * cos(t.heading) + dy * sin(t.heading), l = abs(-dx * sin(t.heading) + dy * cos(t.heading));
      if (l < 1.5 && f > 4 && f < 60) Q0 = f;
    }
  }
}
// 自己这一发的反弹弹道（含擦角误差）写入 OWN
function ownThreat(me, x, y, h) {
  OWN.n.fill(0); OWN.any = 0; OWN.first = 99;
  const br = me.power === 'big' ? 10 : 0, B = getBuckets(br), cnt = me.power === 'spread' ? 3 : 1, np = (HZ - 1) * 2;
  for (let c = 0; c < cnt; c++) {
    const a = h + (cnt === 3 ? (c - 1) * 0.2 : 0);
    for (let z = 0; z < 4; z++) {
      const aa = a + (z === 1 ? 0.014 : z === 2 ? -0.014 : 0);
      const fb = trace(z === 3 ? getBuckets(br + 2) : B, x, y, cos(aa), sin(aa), Q0, 9.5, np + 1, SX, SY, 0);
      for (let k = fb; k <= np; k++) addPts(OWN, SX, SY, k, 1, 0, me.x, me.y, SP, 18.2 + br, 1 + ((k + 1) >> 1)); // 点 k 对应时刻 1+ceil(k/2)
    }
    if (CFG.AMB) branches(br, x, y, cos(a), sin(a), Q0, 9.5, np, (k0, m) => { for (let k = 0; k < m; k++) addPts(OWN, AX, AY, k, 1, 0, me.x, me.y, SP, 17.5 + br, 1 + ((k0 + k + 1) >> 1)); });
  }
}
function stepMe(m, tn) {
  let h = S.heading + tn * TR, x = S.x, y = S.y;
  if (m) { const nx = x + cos(h) * m * SP, ny = y + sin(h) * m * SP; if (!blockedAt(nx, ny) && !blockedByTank(nx, ny, x, y)) { x = nx; y = ny; } else if (!blockedAt(nx, y) && !blockedByTank(nx, y, x, y)) x = nx; else if (!blockedAt(x, ny) && !blockedByTank(x, ny, x, y)) y = ny; }
  return [x, y, h];
}
function decide(st) {
  let a;
  try { a = think(st); } catch (err) {
    inc = null; path = []; a = fallback(st);
  }
  return { move: a.move === a.move ? a.move : 0, turn: a.turn === a.turn ? a.turn : 0, fire: !!a.fire };
}
// 兜底：直接瞄准最近敌人
function fallback({ self, enemies }) {
  if (!enemies.length) return {};
  const t = enemies.reduce((p, q) => Math.hypot(p.x - self.x, p.y - self.y) < Math.hypot(q.x - self.x, q.y - self.y) ? p : q);
  const o = wrap(atan2(t.y - self.y, t.x - self.x) - self.heading), turn = clamp(o / TR, -1, 1);
  return { turn, move: abs(o) < 0.7 ? 1 : 0, fire: abs(o - turn * TR) < 0.03 };
}
function think(st) {
  if (!inited) init(st);
  TICK = st.tick;
  const me = st.self, E = st.enemies;
  if (!E.length) return { move: 0, turn: 0, fire: false };
  S = me; SP = me.power === 'boost' ? 6 : 4;
  calibrate(st); updateTracks(st);
  const cd = me.cooldown || 0;
  traceBullets(st.bullets);
  buildThreat(ME, me.id, me.x, me.y, SP, 2.2); if (CFG.AMB) addBranches(ME, st.bullets, me.id, me.x, me.y, SP, 1.5); OWN.any = 0;
  near = E.filter(e => abs(e.x - me.x) < 120 && abs(e.y - me.y) < 120);
  // 敌人按距离排序，近的参与射击评估
  const es = E.map(e => ({ e, d: sqrt((e.x - me.x) * (e.x - me.x) + (e.y - me.y) * (e.y - me.y)) })).sort((a, b) => a.d - b.d).slice(0, 4);
  targets = []; enemyInfo = [];
  for (const q of es) {
    const k = track[q.e.id]; k.e = q.e; k.W = q.e.power === 'shield' ? 0.5 : 1;
    sampleEnemy(q.e, k, me); targets.push(k);
    enemyInfo.push({ px: k.tx.subarray(ET + 1, 2 * (ET + 1)), py: k.ty.subarray(ET + 1, 2 * (ET + 1)), qx: k.tx.subarray(3 * (ET + 1), 4 * (ET + 1)), qy: k.ty.subarray(3 * (ET + 1), 4 * (ET + 1)), pn: CFG.PN, h: q.e.heading, cd: q.e.cooldown || 0, fc: 0, w: q.e.power === 'shield' ? 0.3 : 1, wide: wideOf(q.e.power), rl: reloadOf(q.e.power) });
  }
  EN0 = enemyInfo[0]; RL = reloadOf(me.power); WIDE = wideOf(me.power);
  const armor = me.power === 'shield' && me.powerLeft > 12; LAMB = CFG.LAM * (armor ? 0.35 : 1); WSS = CFG.WS * (armor ? 0.45 : 1);
  searchShots(me, cd);

  // 导航
  if (st.tick - pathTick >= 6 || !path.length) { planGoal(st); pathTick = st.tick; }
  if (lastPos && abs(lastMove) > 0.5 && abs(lastPos[0] - me.x) + abs(lastPos[1] - me.y) < 0.4) stuck++; else stuck = Math.max(0, stuck - 1);
  if (stuck > 6) { stuck = 0; detour = 14; detourA = [rnd() < 0.5 ? 1 : -1, rnd() < 0.5 ? 1 : -1]; }
  makeWays(me);
  BESTA = best ? best.a : null;
  const need0 = CFG.FIRE + (es[0].d < CFG.HOLDD && (es[0].e.cooldown || 0) < 6 ? CFG.HOLD : 0);

  // 候选计划
  const plans = [];
  if (inc) plans.push(inc);
  for (const m of [1, -1, 0]) { for (const q of [1, 2, 4]) if (q !== 4 || best) plans.push([99, m, q, 0]); plans.push([99, m, 0, 0], [99, m, 0, 1], [99, m, 0, -1]); }
  plans.push([99, 1, 3, 0], [99, -1, 5, 0]);
const fireT = now0 && now0.v >= need0 ? clamp(now0.df / TR, -1, 1) : null;
  if (fireT !== null) ownThreat(me, me.x, me.y, me.heading + fireT * TR);
  if (fireT !== null) for (const m of [1, -1, 0]) for (const q of [[99, 1, 2, 0], [99, -1, 2, 0], [99, 1, 0, 1], [99, 1, 0, -1], [99, -1, 0, 1], [99, -1, 0, -1], [99, 1, 0, 0], [99, -1, 0, 0]]) plans.push([1, m, 0, fireT, ...q]);
  const seg = first => {
    const u = rnd(), m = u < 0.42 ? 1 : u < 0.84 ? -1 : u < 0.95 ? 0 : 0.5, d = 1 + ((rnd() * (first ? 10 : 14)) | 0), v = rnd();
    if (v < 0.2) return [d, m, 0, 1]; if (v < 0.4) return [d, m, 0, -1]; if (v < 0.52) return [d, m, 0, 0];
    if (v < 0.68) return [d, m, 1, 0]; if (v < 0.8) return [d, m, 2, 0]; if (v < 0.88) return best ? [d, m, 4, 0] : [d, m, 1, 0];
    return v < 0.95 ? [d, 1, 3, 0] : [d, -1, 5, 0];
  };
  // 随机计划，或对 base 做局部变异
  const gen = base => {
    if (base) {
      const p = base.slice(), k = ((rnd() * p.length / 4) | 0) * 4, u = rnd();
      if (u < 0.3) p[k] = Math.max(1, Math.min(p[k], 24) + ((rnd() * 9) | 0) - 4);
      else if (u < 0.55) { const g = seg(false); p[k + 1] = g[1]; p[k + 2] = g[2]; p[k + 3] = g[3]; }
      else if (u < 0.8) { const g = seg(true); g[0] = 1 + (g[0] >> 1); p.unshift(...g); if (p.length > 20) p.length = 20; }
      else { const g = seg(false); p.length = k + 4; p[k] = Math.min(p[k], 1 + ((rnd() * 12) | 0)); p.push(...g); }
      return p;
    }
    const n = 1 + ((rnd() * 3.5) | 0); let p = [];
    if (fireT !== null && rnd() < 0.4) p = [1, rnd() < 0.5 ? 1 : -1, 0, fireT];
    for (let i = 0; i < n; i++) p.push(...seg(i === 0));
    return p;
  };
  while (plans.length < CFG.NP) plans.push(gen(inc && plans.length % 3 === 0 ? inc : null));
  // 长时间没有交火机会时，逐步提高推进意愿，避免隔墙对峙
  if (st.tick < 5 || los(me.x, me.y, es[0].e.x, es[0].e.y, 14)) lastFight = st.tick;
  const wn = CFG.WN * (1 + Math.min(3, Math.max(0, st.tick - lastFight - 60) / 100));
  const d0 = dgAt(me.x, me.y);
  let pick = null, ps = -1e18, alive = 0;
  let long = null, ld = -1;
  for (let i = 0; i < plans.length + CFG.X1 + CFG.X2; i++) {
    let p;
    if (i < CFG.NP) p = plans[i];
    else if (i < CFG.NP + CFG.X1) p = gen(i & 3 ? pick.p : null);            // 围绕最优解细化
    else { if (pick.death > HZ) break; p = gen(i % 3 ? (i & 1 ? long : pick.p) : null); } // 还没找到生路：加大搜索
    const isF = fireT !== null && p[0] === 1 && p[2] === 0 && p[3] === fireT; simPlan(p, isF);
    let s = 0, dp = 0;
    if (RDEATH > ld) { ld = RDEATH; long = p; }
    if (RDEATH <= HZ) dp = WSS * (1 - 0.3 * RDEATH / HZ); else alive++;
    if (isF && ODEATH <= HZ) dp = Math.max(dp, WSS * (1 - 0.3 * ODEATH / HZ) * Math.max(0.05, 1 - now0.v) * CFG.OWNW);
    if (RSOFT) s -= CFG.SOFT;
    const fv = isF ? now0.v * CFG.WHIT : 0;
    if (s - (RDEATH <= HZ && CFG.DOOM ? 0.3 * dp : dp) + CFG.WD + wn * 1.6 + 12 < ps) continue;
    if (RDEATH > 3 || fv > 0) {
      let wb = 0; s += CFG.WD * 0.5 * duelRun(0, fv); wb += WINB; s += CFG.WD * 0.5 * duelRun(1, fv); wb += WINB;
      if (RDEATH <= HZ && CFG.DOOM) dp *= 1 - wb * 0.5;
    }
    s -= dp;
    if (d0 < 3900) {
      const a = RDEATH > 12 ? 12 : RDEATH - 1, b = RDEATH > 24 ? 24 : a, c = RDEATH > HZ ? HZ : b;
      if (a > 0) s += wn * ((d0 - dgAt(PX[a], PY[a])) / 48 * 0.5 + (d0 - dgAt(PX[b], PY[b])) / 96 * 0.3 + (d0 - dgAt(PX[c], PY[c])) / 144 * 0.4);
    }
    if (p === inc) s += CFG.STICK;
    if (detour > 0 && FM === detourA[0]) s += 10;
    if (s > ps) { ps = s; pick = { p, m: FM, t: FT, death: RDEATH, fv }; }
  }
  if (detour > 0) detour--;
  pick.p0 = stepMe(pick.m, pick.t); pick.alive = alive / CFG.NP;
  { const p = pick.p.slice(); p[0]--; if (p[0] <= 0) { if (p.length > 4) p.splice(0, 4); else p[0] = 1; } inc = p; }

  // 开火确认：按动作后的真实车位和朝向再评估，并检查反弹自伤
  let fire = false, need = CFG.FIRE;
  if (es[0].d < CFG.HOLDD && (es[0].e.cooldown || 0) < 6) need += CFG.HOLD;
  if (cd <= 1) {
    const p = pick.p0, v = shotValue(p[0], p[1], p[2], 0, me, me.power), rough = SELFHIT;
    if (pick.fv > 0) fire = v >= Math.min(need, now0.v * 0.5);
    else if (v > 0.6 || (v >= CFG.FREE && es[0].d > 330)) {
      ownThreat(me, p[0], p[1], p[2]);
      let al = 0, n = 0; const f = [1, pick.m, 0, pick.t];
      if (OWN.any) for (let i = 0; i < plans.length; i += 3) { simPlan(f.concat(plans[i]), true); n++; if (RDEATH > HZ && ODEATH > HZ) al++; }
      const r = n ? al / n : 1;
      fire = r > 0.3 || (1 - v) * (1 - r) < 0.25 * v;
    }
    OWN.any = 0;
  }
  prev = { [me.id]: cd }; for (const e of E) prev[e.id] = e.cooldown || 0;
  lastPos = [me.x, me.y]; lastMove = pick.m;
  return { move: pick.m, turn: pick.t, fire };
}