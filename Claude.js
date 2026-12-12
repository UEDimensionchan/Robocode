// @name Claude
// 俯视角坦克竞技场机器人：网格寻路 + 反弹弹道搜索 + 全弹道模拟躲避

var INF = 1e18, BS = 19, R = 16;
var W = 1200, H = 720;
var nW = 0, WX0 = null, WY0 = null, WX1 = null, WY1 = null;
var CS = 20, GC = 0, GR = 0, NC = 0;
var blk = null, pen = null, gd = null, gp = null, hK = null, hV = null, hN = 0, HPK = 0;
var inited = false, CAST_AX = -1;
var eTrack = {};
var lastX = -1, lastY = -1, lastCmd = 0, maxSp = 4;
var stuck = 0, escT = 0, escM = -1, escR = 1;
var sDir = 1, sTimer = 30, moveSign = 1;
var targetId = -1, goalX = 0, goalY = 0, goalKind = 0, goalCell = -1, path = [];
var preX = -1, preY = -1, lastBest = null, startCell = -1, replanFlag = true;
var TS_T = INF, TS_S = false, TS_D = INF, TS_SELF = INF;
var OUTX = 0, OUTY = 0;
var PR = { shield: 3, rapid: 2.2, big: 2, spread: 1.7, boost: 1 };

function wrap(a) { return Math.atan2(Math.sin(a), Math.cos(a)); }
function clamp(v, a, b) { return v < a ? a : (v > b ? b : v); }

function distRect(px, py, i) {
  var dx = WX0[i] - px; if (px - WX1[i] > dx) dx = px - WX1[i]; if (dx < 0) dx = 0;
  var dy = WY0[i] - py; if (py - WY1[i] > dy) dy = py - WY1[i]; if (dy < 0) dy = 0;
  return Math.sqrt(dx * dx + dy * dy);
}

function init(s) {
  W = s.width || 1200; H = s.height || 720;
  var ws = s.walls || [];
  nW = ws.length;
  WX0 = new Float64Array(nW); WY0 = new Float64Array(nW);
  WX1 = new Float64Array(nW); WY1 = new Float64Array(nW);
  for (var i = 0; i < nW; i++) {
    var w = ws[i];
    WX0[i] = w[0]; WY0[i] = w[1]; WX1[i] = w[0] + w[2]; WY1[i] = w[1] + w[3];
  }
  GC = Math.ceil(W / CS); GR = Math.ceil(H / CS); NC = GC * GR;
  blk = new Uint8Array(NC); pen = new Uint8Array(NC);
  gd = new Float64Array(NC); gp = new Int32Array(NC);
  hK = new Float64Array(NC * 8 + 16); hV = new Int32Array(NC * 8 + 16);
  for (var cy = 0; cy < GR; cy++) for (var cx = 0; cx < GC; cx++) {
    var px = (cx + 0.5) * CS, py = (cy + 0.5) * CS, c = cy * GC + cx;
    var m = Math.min(px, W - px, py, H - py);
    for (var j = 0; j < nW; j++) { var d = distRect(px, py, j); if (d < m) m = d; }
    if (m < 19) blk[c] = 1; else if (m < 30) pen[c] = 6; else if (m < 42) pen[c] = 2;
  }
  inited = true;
}

// ---------- geometry ----------
function tankBlocked(x, y) {
  if (x < R || y < R || x > W - R || y > H - R) return true;
  for (var i = 0; i < nW; i++) {
    var dx = x < WX0[i] ? WX0[i] - x : (x > WX1[i] ? x - WX1[i] : 0);
    var dy = y < WY0[i] ? WY0[i] - y : (y > WY1[i] ? y - WY1[i] : 0);
    if (dx * dx + dy * dy < R * R) return true;
  }
  return false;
}
function tankBlockedL(x, y, L) {
  if (x < R || y < R || x > W - R || y > H - R) return true;
  for (var k = 0; k < L.length; k++) {
    var i = L[k];
    var dx = x < WX0[i] ? WX0[i] - x : (x > WX1[i] ? x - WX1[i] : 0);
    var dy = y < WY0[i] ? WY0[i] - y : (y > WY1[i] ? y - WY1[i] : 0);
    if (dx * dx + dy * dy < R * R) return true;
  }
  return false;
}

// nearest wall/border hit along unit ray (dx,dy), circle radius r, up to maxT px
function castRay(ox, oy, dx, dy, r, maxT) {
  var best = maxT, ax = -1, t;
  if (dx > 0) { t = (W - r - ox) / dx; if (t < 0) t = 0; if (t < best) { best = t; ax = 0; } }
  else if (dx < 0) { t = (r - ox) / dx; if (t < 0) t = 0; if (t < best) { best = t; ax = 0; } }
  if (dy > 0) { t = (H - r - oy) / dy; if (t < 0) t = 0; if (t < best) { best = t; ax = 1; } }
  else if (dy < 0) { t = (r - oy) / dy; if (t < 0) t = 0; if (t < best) { best = t; ax = 1; } }
  var idx = dx !== 0 ? 1 / dx : 0, idy = dy !== 0 ? 1 / dy : 0;
  for (var i = 0; i < nW; i++) {
    var x0 = WX0[i] - r, x1 = WX1[i] + r, y0 = WY0[i] - r, y1 = WY1[i] + r;
    var tmin, tmax, a;
    if (dx !== 0) {
      var t1 = (x0 - ox) * idx, t2 = (x1 - ox) * idx;
      if (t1 > t2) { tmin = t2; tmax = t1; } else { tmin = t1; tmax = t2; }
      a = 0;
    } else {
      if (ox < x0 || ox > x1) continue;
      tmin = -INF; tmax = INF; a = 0;
    }
    if (dy !== 0) {
      var t3 = (y0 - oy) * idy, t4 = (y1 - oy) * idy;
      if (t3 > t4) { var q = t3; t3 = t4; t4 = q; }
      if (t3 > tmin) { tmin = t3; a = 1; }
      if (t4 < tmax) tmax = t4;
    } else if (oy < y0 || oy > y1) continue;
    if (tmax < tmin || tmin < 1e-7 || tmin >= best) continue;
    best = tmin; ax = a;
  }
  CAST_AX = ax;
  return best;
}

function segRect(x0, y0, dx, dy, ax0, ay0, ax1, ay1) {
  var tmin = 0, tmax = 1;
  if (dx > -1e-12 && dx < 1e-12) { if (x0 < ax0 || x0 > ax1) return false; }
  else {
    var t1 = (ax0 - x0) / dx, t2 = (ax1 - x0) / dx;
    if (t1 > t2) { var q = t1; t1 = t2; t2 = q; }
    if (t1 > tmin) tmin = t1; if (t2 < tmax) tmax = t2;
    if (tmin > tmax) return false;
  }
  if (dy > -1e-12 && dy < 1e-12) { if (y0 < ay0 || y0 > ay1) return false; }
  else {
    var t3 = (ay0 - y0) / dy, t4 = (ay1 - y0) / dy;
    if (t3 > t4) { var q2 = t3; t3 = t4; t4 = q2; }
    if (t3 > tmin) tmin = t3; if (t4 < tmax) tmax = t4;
    if (tmin > tmax) return false;
  }
  return true;
}

// does segment cross any wall expanded by pad
function segBlocked(x0, y0, x1, y1, pad) {
  var dx = x1 - x0, dy = y1 - y0;
  for (var i = 0; i < nW; i++) {
    var ax0 = WX0[i] - pad, ax1 = WX1[i] + pad, ay0 = WY0[i] - pad, ay1 = WY1[i] + pad;
    if ((x0 < ax0 && x1 < ax0) || (x0 > ax1 && x1 > ax1) || (y0 < ay0 && y1 < ay0) || (y0 > ay1 && y1 > ay1)) continue;
    if (x0 > ax0 && x0 < ax1 && y0 > ay0 && y0 < ay1) {
      // start already inside padded box: test against a thinner box
      var p2 = pad > 4 ? 4 : 0;
      if (segRect(x0, y0, dx, dy, WX0[i] - p2, WY0[i] - p2, WX1[i] + p2, WY1[i] + p2)) return true;
      continue;
    }
    if (segRect(x0, y0, dx, dy, ax0, ay0, ax1, ay1)) return true;
  }
  return false;
}

// ---------- grid ----------
function cellCX(c) { return (c % GC + 0.5) * CS; }
function cellCY(c) { return (((c / GC) | 0) + 0.5) * CS; }
function cellOf(x, y) {
  var cx = clamp(Math.floor(x / CS), 0, GC - 1), cy = clamp(Math.floor(y / CS), 0, GR - 1);
  var c = cy * GC + cx;
  if (!blk[c]) return c;
  var best = c, bd = INF;
  for (var ry = -3; ry <= 3; ry++) for (var rx = -3; rx <= 3; rx++) {
    var nx = cx + rx, ny = cy + ry;
    if (nx < 0 || ny < 0 || nx >= GC || ny >= GR) continue;
    var n = ny * GC + nx;
    if (blk[n]) continue;
    var px = (nx + 0.5) * CS - x, py = (ny + 0.5) * CS - y, d = px * px + py * py;
    if (d < bd) { bd = d; best = n; }
  }
  return best;
}

function hpush(v, k) {
  var i = hN++;
  while (i > 0) {
    var p = (i - 1) >> 1;
    if (hK[p] <= k) break;
    hK[i] = hK[p]; hV[i] = hV[p]; i = p;
  }
  hK[i] = k; hV[i] = v;
}
function hpop() {
  var v = hV[0]; HPK = hK[0]; hN--;
  if (hN > 0) {
    var k = hK[hN], x = hV[hN], i = 0;
    for (;;) {
      var l = 2 * i + 1;
      if (l >= hN) break;
      var r = l + 1, c = (r < hN && hK[r] < hK[l]) ? r : l;
      if (hK[c] >= k) break;
      hK[i] = hK[c]; hV[i] = hV[c]; i = c;
    }
    hK[i] = k; hV[i] = x;
  }
  return v;
}
var DX8 = [1, -1, 0, 0, 1, 1, -1, -1], DY8 = [0, 0, 1, -1, 1, -1, 1, -1];
function dijkstra(sc) {
  for (var i = 0; i < NC; i++) { gd[i] = 1e9; gp[i] = -1; }
  hN = 0; gd[sc] = 0; hpush(sc, 0);
  while (hN > 0) {
    var u = hpop();
    if (HPK > gd[u]) continue;
    var ux = u % GC, uy = (u / GC) | 0;
    for (var k = 0; k < 8; k++) {
      var nx = ux + DX8[k], ny = uy + DY8[k];
      if (nx < 0 || ny < 0 || nx >= GC || ny >= GR) continue;
      var v = ny * GC + nx;
      if (blk[v]) continue;
      var w = 10;
      if (k >= 4) {
        if (blk[uy * GC + nx] || blk[ny * GC + ux]) continue;
        w = 14;
      }
      var nd = gd[u] + w + pen[v];
      if (nd < gd[v]) { gd[v] = nd; gp[v] = u; hpush(v, nd); }
    }
  }
}
function pathPx(c) { return gd[c] * CS / 10; }

// ---------- shooting ----------
// trace a shot from (ox,oy) at angle ang; enemies ens: {x,y,vx,vy}
function traceShot(ox, oy, ang, r, maxT, ens, sx, sy) {
  var dx = Math.cos(ang), dy = Math.sin(ang), x = ox, y = oy, t0 = 0, rem = maxT * BS, bounced = false;
  TS_T = INF; TS_S = false; TS_D = INF; TS_SELF = INF;
  var thr = R + r - 3, sthr = R + r + 7, ne = ens.length;
  for (var n = 0; n < 18 && rem > 0.01; n++) {
    var seg = castRay(x, y, dx, dy, r, rem), ax = CAST_AX;
    var dt = seg / BS, bvx = dx * BS, bvy = dy * BS;
    if (TS_T === INF) {
      for (var k = 0; k < ne; k++) {
        var e = ens[k];
        var Dx = x - (e.x + e.vx * (t0 + 1)), Dy = y - (e.y + e.vy * (t0 + 1));
        var Wx = bvx - e.vx, Wy = bvy - e.vy, ww = Wx * Wx + Wy * Wy;
        var tau = ww > 0 ? -(Dx * Wx + Dy * Wy) / ww : 0;
        if (tau < 0) tau = 0; else if (tau > dt) tau = dt;
        var cx = Dx + Wx * tau, cy = Dy + Wy * tau, d = Math.sqrt(cx * cx + cy * cy);
        if (d < thr) {
          var th = t0 + tau;
          if (th < TS_T) {
            TS_T = th; TS_D = d;
            var Sx = x - e.x, Sy = y - e.y, ta = -(Sx * dx + Sy * dy);
            if (ta < 0) ta = 0; else if (ta > seg) ta = seg;
            var qx = Sx + dx * ta, qy = Sy + dy * ta;
            TS_S = qx * qx + qy * qy < thr * thr;
          }
        }
      }
    }
    if (bounced && TS_SELF === INF) {
      var Px = x - sx, Py = y - sy, tb = -(Px * dx + Py * dy);
      if (tb < 0) tb = 0; else if (tb > seg) tb = seg;
      var rx = Px + dx * tb, ry = Py + dy * tb;
      if (rx * rx + ry * ry < sthr * sthr) TS_SELF = t0 + tb / BS;
    }
    if (TS_T !== INF && (TS_SELF !== INF || t0 + dt > TS_T + 14)) break;
    x += dx * seg; y += dy * seg; rem -= seg; t0 += dt;
    if (ax < 0) break;
    if (ax === 0) dx = -dx; else dy = -dy;
    bounced = true;
  }
}
function shotSafe() {
  if (TS_SELF === INF) return true;
  return TS_SELF > TS_T + 5 && TS_SELF > 12;
}

// ---------- bullets for dodging ----------
function makePath(x, y, dx, dy, sp, r, harm, L, start) {
  var px = new Float64Array(L + 1), py = new Float64Array(L + 1), hm = new Uint8Array(L + 1);
  for (var t = 0; t <= L; t++) {
    if (t > start) {
      var rem = sp;
      for (var n = 0; n < 5 && rem > 1e-6; n++) {
        var tc = castRay(x, y, dx, dy, r, rem);
        if (CAST_AX < 0) { x += dx * rem; y += dy * rem; break; }
        x += dx * tc; y += dy * tc; rem -= tc;
        if (CAST_AX === 0) dx = -dx; else dy = -dy;
        x += (dx > 0 ? 0.01 : -0.01); y += (dy > 0 ? 0.01 : -0.01);
        harm = 1;
      }
      hm[t] = harm;
    } else hm[t] = 0;
    px[t] = x; py[t] = y;
  }
  return { px: px, py: py, hm: hm, L: L, r: r, w: 1 };
}

function buildBullets(s, HZ) {
  var me = s.self, out = [], lim = R + maxSp * HZ + 40;
  var bs = s.bullets || [];
  for (var i = 0; i < bs.length; i++) {
    var b = bs[i];
    var sp = Math.sqrt(b.vx * b.vx + b.vy * b.vy);
    if (sp < 0.01) continue;
    var L = Math.min(HZ, (b.life | 0) - 1);
    if (L < 1) continue;
    var harm = (b.owner !== me.id || b.bounced) ? 1 : 0;
    var p = makePath(b.x, b.y, b.vx / sp, b.vy / sp, sp, b.radius || 0, harm, L, 0);
    var md = INF;
    for (var t = 0; t <= L; t++) {
      var ddx = p.px[t] - me.x, ddy = p.py[t] - me.y, dd = ddx * ddx + ddy * ddy;
      if (dd < md) md = dd;
    }
    if (md < lim * lim) out.push(p);
  }
  // virtual bullets: enemies that may fire soon
  var en = s.enemies;
  for (var k = 0; k < en.length; k++) {
    var e = en[k];
    var ex = me.x - e.x, ey = me.y - e.y, d = Math.sqrt(ex * ex + ey * ey);
    if (d > 560) continue;
    var fs = e.cooldown <= 1 ? 1 : e.cooldown;
    if (fs > 5) continue;
    var toMe = Math.atan2(ey, ex);
    var a = e.aim + clamp(wrap(toMe - e.aim), -0.25 * fs, 0.25 * fs);
    var er = e.power === 'big' ? 10 : 0;
    var w = (d < 260 ? 0.55 : 0.4) / fs;
    var vp = makePath(e.x, e.y, Math.cos(a), Math.sin(a), BS, er, 1, HZ, fs - 1);
    vp.w = w; out.push(vp);
    if (e.power === 'spread') {
      for (var o = -1; o <= 1; o += 2) {
        var v2 = makePath(e.x, e.y, Math.cos(a + 0.2 * o), Math.sin(a + 0.2 * o), BS, 0, 1, HZ, fs - 1);
        v2.w = w * 0.8; out.push(v2);
      }
    }
  }
  return out;
}

function simPlan(me, B, NWL, en, m1, t1, k, m2, t2, HZ, dead) {
  var x = me.x, y = me.y, h = me.heading, cost = 0, nb = B.length;
  for (var j = 0; j < nb; j++) dead[j] = 0;
  var ne = en.length;
  for (var t = 1; t <= HZ; t++) {
    var m = t <= k ? m1 : m2, tr = t <= k ? t1 : t2;
    h = wrap(h + clamp(tr, -1, 1) * 0.17);
    var mm = clamp(m, -1, 1) * maxSp;
    var ddx = Math.cos(h) * mm, ddy = Math.sin(h) * mm;
    var nx = tankBlockedL(x + ddx, y, NWL) ? x : x + ddx;
    var ny = tankBlockedL(nx, y + ddy, NWL) ? y : y + ddy;
    var ok = true;
    for (var q = 0; q < ne; q++) {
      var ox = nx - en[q].x, oy = ny - en[q].y;
      if (ox * ox + oy * oy < 1024) { ok = false; break; }
    }
    if (ok) { x = nx; y = ny; }
    var f = 1 / (1 + 0.09 * t);
    for (j = 0; j < nb; j++) {
      if (dead[j]) continue;
      var b = B[j];
      if (t > b.L || !b.hm[t]) continue;
      var ax = b.px[t - 1], ay = b.py[t - 1], sx = b.px[t] - ax, sy = b.py[t] - ay;
      var l2 = sx * sx + sy * sy, u = l2 > 0 ? ((x - ax) * sx + (y - ay) * sy) / l2 : 0;
      if (u < 0) u = 0; else if (u > 1) u = 1;
      var qx = ax + sx * u - x, qy = ay + sy * u - y, d2 = qx * qx + qy * qy;
      var thr = R + b.r + 1.5, nm = thr + 11;
      if (d2 < thr * thr) { cost += 1000 * b.w * f; dead[j] = 1; }
      else if (d2 < nm * nm) cost += (nm - Math.sqrt(d2)) * 6 * b.w * f;
    }
  }
  OUTX = x; OUTY = y;
  return cost;
}

var PLANS = [];
(function () {
  var ms = [1, -1, 0.5, -0.5, 0], ts = [-1, 0, 1];
  for (var a = 0; a < ms.length; a++) for (var b = 0; b < ts.length; b++) PLANS.push([ms[a], ts[b], 99, 0, 0]);
  PLANS.push([0, 1, 5, 1, 0], [0, 1, 5, -1, 0], [0, -1, 5, 1, 0], [0, -1, 5, -1, 0]);
  PLANS.push([1, 1, 6, 1, 0], [1, -1, 6, 1, 0], [-1, 1, 6, -1, 0], [-1, -1, 6, -1, 0]);
  PLANS.push([1, 0, 6, -1, 0], [-1, 0, 6, 1, 0], [1, 1, 3, 1, -1], [1, -1, 3, 1, 1], [-1, 1, 3, -1, -1], [-1, -1, 3, -1, 1]);
})();

function dodge(s, nav) {
  var me = s.self, HZ = 26;
  var B = buildBullets(s, HZ);
  if (!B.length) return nav;
  var NWL = [], rad = R + maxSp * HZ + 12;
  for (var i = 0; i < nW; i++) if (distRect(me.x, me.y, i) < rad) NWL.push(i);
  var dead = new Uint8Array(B.length);
  var shield = me.power === 'shield' ? 0.35 : 1;
  var navCost = simPlan(me, B, NWL, s.enemies, nav[0], nav[1], 99, 0, 0, HZ, dead) * shield;
  var nex = OUTX, ney = OUTY;
  if (navCost < 0.5) return nav;
  var best = nav, bc = navCost;
  for (var p = 0; p < PLANS.length; p++) {
    var P = PLANS[p];
    var c = simPlan(me, B, NWL, s.enemies, P[0], P[1], P[2], P[3], P[4], HZ, dead) * shield;
    var ddx = OUTX - nex, ddy = OUTY - ney;
    c += 0.3 * Math.sqrt(ddx * ddx + ddy * ddy);
    if (c < bc - 0.01) { bc = c; best = [P[0], P[1]]; }
  }
  return best;
}

// ---------- planning ----------
function ranges(me, T) {
  if (me.power === 'shield' && me.powerLeft > 30) return [150, 50, 320];
  if (T.power === 'shield') return [330, 210, 470];
  if (me.power === 'rapid' || me.power === 'spread' || me.power === 'big') return [210, 110, 400];
  return [270, 150, 430];
}

function pickTarget(s) {
  var me = s.self, en = s.enemies, best = en[0], bd = INF;
  for (var i = 0; i < en.length; i++) {
    var e = en[i], c = cellOf(e.x, e.y);
    var d = gd[c] < 1e8 ? pathPx(c) : 3000 + Math.hypot(e.x - me.x, e.y - me.y);
    if (e.id === targetId) d *= 0.85;
    if (d < bd) { bd = d; best = e; }
  }
  targetId = best.id;
  return best;
}

function pickItem(s, T) {
  var me = s.self, items = s.items || [];
  if (me.power === 'shield' && me.powerLeft > 40) return null;
  var best = null, bs = -INF;
  for (var i = 0; i < items.length; i++) {
    var it = items[i], p = PR[it.type] || 1;
    if (me.power === it.type && me.powerLeft > 0) p *= 0.5;
    if ((me.power === 'big' || me.power === 'spread') && me.powerLeft >= 2 && it.type !== 'shield') p *= 0.6;
    var c = cellOf(it.x, it.y);
    if (gd[c] >= 1e8) continue;
    var pd = pathPx(c);
    var ed = Math.hypot(T.x - it.x, T.y - it.y);
    var lim = 90 + 120 * p;
    if (ed < pd * 0.6) lim *= 0.5;
    if (pd > lim) continue;
    var sc = p * 200 - pd;
    if (sc > bs) { bs = sc; best = it; }
  }
  return best;
}

function replan(s, T) {
  var me = s.self;
  goalKind = 0;
  var it = pickItem(s, T);
  if (it) {
    goalKind = 2; goalX = it.x; goalY = it.y; goalCell = cellOf(it.x, it.y);
  } else {
    var rr = ranges(me, T), rI = rr[0], rmin = rr[1], rmax = rr[2];
    var bestC = -1, bc = INF;
    var cx0 = Math.max(0, Math.floor((T.x - rmax) / CS)), cx1 = Math.min(GC - 1, Math.floor((T.x + rmax) / CS));
    var cy0 = Math.max(0, Math.floor((T.y - rmax) / CS)), cy1 = Math.min(GR - 1, Math.floor((T.y + rmax) / CS));
    for (var cy = cy0; cy <= cy1; cy++) for (var cx = cx0; cx <= cx1; cx++) {
      var c = cy * GC + cx;
      if (blk[c] || gd[c] >= 1e8) continue;
      var px = (cx + 0.5) * CS, py = (cy + 0.5) * CS;
      var d = Math.hypot(px - T.x, py - T.y);
      if (d < rmin || d > rmax) continue;
      var cost = pathPx(c) + 0.6 * Math.abs(d - rI) + pen[c] * 3;
      if (c === goalCell) cost -= 25;
      if (cost >= bc) continue;
      if (segBlocked(px, py, T.x, T.y, 3)) continue;
      bc = cost; bestC = c;
    }
    if (bestC < 0) bestC = cellOf(T.x, T.y);
    goalKind = 1; goalCell = bestC; goalX = cellCX(bestC); goalY = cellCY(bestC);
  }
  path = [];
  if (gd[goalCell] < 1e8) {
    var c2 = goalCell, n = 0;
    while (c2 >= 0 && c2 !== startCell && n < 500) { path.push(c2); c2 = gp[c2]; n++; }
    path.reverse();
  }
  // pre-aim: first cell along enemy->me path visible from me
  preX = -1;
  var ce = cellOf(T.x, T.y), k = 0;
  if (gd[ce] < 1e8) {
    while (ce >= 0 && k < 160) {
      var qx = cellCX(ce), qy = cellCY(ce);
      if (!segBlocked(me.x, me.y, qx, qy, 1)) { preX = qx; preY = qy; break; }
      if (ce === startCell) break;
      ce = gp[ce]; k++;
    }
  }
}

function steer(me, ang, sp) {
  var d = wrap(ang - me.heading), ad = Math.abs(d);
  var back = moveSign > 0 ? ad > Math.PI / 2 + 0.35 : ad > Math.PI / 2 - 0.35;
  var m = 1;
  if (back) { d = wrap(d + Math.PI); m = -1; }
  var turn = clamp(d / 0.17, -1, 1), a2 = Math.abs(d);
  var mv = a2 > 1.2 ? 0 : (a2 > 0.5 ? 0.35 : 1);
  return [mv * m * sp, turn];
}

function navAction(s, T) {
  var me = s.self;
  if (escT > 0) { escT--; return [escM, escR]; }
  var dx = T.x - me.x, dy = T.y - me.y, d = Math.sqrt(dx * dx + dy * dy) || 1;
  var rr = ranges(me, T), rI = rr[0], rmax = rr[2];
  var los = d < rmax + 50 && !segBlocked(me.x, me.y, T.x, T.y, 3);
  if (goalKind !== 2 && los) {
    var ux = dx / d, uy = dy / d;
    if (--sTimer <= 0) { sDir = -sDir; sTimer = 16 + Math.floor(Math.random() * 30); }
    var kk = clamp((d - rI) / 120, -1, 1);
    for (var tries = 0; tries < 2; tries++) {
      var mx = -uy * sDir + ux * kk * 0.9, my = ux * sDir + uy * kk * 0.9;
      var ml = Math.sqrt(mx * mx + my * my) || 1;
      mx /= ml; my /= ml;
      if (tankBlocked(me.x + mx * 30, me.y + my * 30) && tries === 0) { sDir = -sDir; sTimer = 20; continue; }
      return steer(me, Math.atan2(my, mx), 1);
    }
  }
  var tx = goalX, ty = goalY;
  if (path.length) {
    var lim = Math.min(path.length, 26), found = -1;
    for (var i = lim - 1; i >= 0; i--) {
      var c = path[i];
      if (!segBlocked(me.x, me.y, cellCX(c), cellCY(c), 16.5)) { found = i; break; }
    }
    var fi = found >= 0 ? found : 0;
    if (!(fi === path.length - 1 && goalKind === 2)) { tx = cellCX(path[fi]); ty = cellCY(path[fi]); }
  }
  var gx = tx - me.x, gy = ty - me.y;
  if (gx * gx + gy * gy < 100) {
    // at goal: face perpendicular to the expected threat line, ready to dodge
    var ref = preX >= 0 ? Math.atan2(preY - me.y, preX - me.x) : Math.atan2(dy, dx);
    var want = ref + Math.PI / 2, dd = wrap(want - me.heading);
    if (Math.abs(dd) > Math.PI / 2) dd = wrap(dd + Math.PI);
    return [0, clamp(dd / 0.17, -1, 1)];
  }
  return steer(me, Math.atan2(gy, gx), 1);
}

// ---------- gun ----------
function gun(s, T, act) {
  var me = s.self;
  var r = (me.power === 'big' && me.powerLeft > 0) ? 10 : 0;
  // our position after this frame's move (engine moves before firing)
  var h = wrap(me.heading + clamp(act[1], -1, 1) * 0.17), mm = clamp(act[0], -1, 1) * maxSp;
  var ddx = Math.cos(h) * mm, ddy = Math.sin(h) * mm;
  var ox = tankBlocked(me.x + ddx, me.y) ? me.x : me.x + ddx;
  var oy = tankBlocked(ox, me.y + ddy) ? me.y : me.y + ddy;
  var ens = [], en = s.enemies;
  for (var i = 0; i < en.length; i++) {
    var tr = eTrack[en[i].id];
    ens.push({ x: en[i].x, y: en[i].y, vx: tr ? tr.vx * 0.85 : 0, vy: tr ? tr.vy * 0.85 : 0 });
  }
  var MAXT = 48;
  var bestA = null, bestS = INF;
  var evalA = function (a) {
    traceShot(ox, oy, a, r, MAXT, ens, ox, oy);
    if (TS_T === INF || !shotSafe()) return;
    var rot = Math.abs(wrap(a - me.aim)) / 0.25;
    var sc = TS_T + Math.max(0, rot - 1) * 1.6 + (TS_S ? 0 : 5) + TS_D * 0.35;
    if (sc < bestS) { bestS = sc; bestA = a; }
  };
  var N = 160;
  for (var j = 0; j < N; j++) evalA(-Math.PI + (j + 0.5) * 2 * Math.PI / N);
  for (i = 0; i < ens.length; i++) {
    var e = ens[i], ex = e.x - ox, ey = e.y - oy;
    evalA(Math.atan2(ey, ex));
    // linear intercept
    var a2 = e.vx * e.vx + e.vy * e.vy - BS * BS, b2 = 2 * (ex * e.vx + ey * e.vy), c2 = ex * ex + ey * ey;
    var disc = b2 * b2 - 4 * a2 * c2;
    if (disc >= 0) {
      var tt = (-b2 - Math.sqrt(disc)) / (2 * a2);
      if (tt < 0) tt = (-b2 + Math.sqrt(disc)) / (2 * a2);
      if (tt > 0) evalA(Math.atan2(ey + e.vy * (tt + 1), ex + e.vx * (tt + 1)));
    }
  }
  if (lastBest !== null) for (j = -5; j <= 5; j++) evalA(lastBest + j * 0.01);
  for (j = -6; j <= 6; j++) evalA(me.aim + j * 0.04);
  if (bestA !== null) {
    var c0 = bestA;
    for (j = -6; j <= 6; j++) if (j) evalA(c0 + j * 0.005);
  }
  lastBest = bestA;
  var aim;
  if (bestA !== null) aim = bestA;
  else if (preX >= 0) aim = Math.atan2(preY - oy, preX - ox);
  else aim = Math.atan2(T.y - oy, T.x - ox);
  // fire check with the turret angle after this frame's rotation
  var fire = false;
  if (me.cooldown <= 1) {
    var post = wrap(me.aim + clamp(wrap(aim - me.aim), -0.25, 0.25));
    traceShot(ox, oy, post, r, MAXT, ens, ox, oy);
    if (TS_T !== INF && shotSafe()) {
      var spread = me.power === 'spread';
      var lim = TS_S ? 44 : 28;
      if (spread || me.power === 'rapid') lim += 8;
      if (TS_T <= lim) fire = true;
    }
  }
  return [aim, fire];
}

// ---------- main ----------
function track(s) {
  var me = s.self, en = s.enemies;
  for (var i = 0; i < en.length; i++) {
    var e = en[i], tr = eTrack[e.id];
    if (!tr) { eTrack[e.id] = { x: e.x, y: e.y, vx: 0, vy: 0 }; continue; }
    var vx = e.x - tr.x, vy = e.y - tr.y;
    if (vx * vx + vy * vy > 64) { vx = 0; vy = 0; }
    tr.vx = tr.vx * 0.35 + vx * 0.65; tr.vy = tr.vy * 0.35 + vy * 0.65;
    tr.x = e.x; tr.y = e.y;
  }
  if (lastX >= 0) {
    var mv = Math.hypot(me.x - lastX, me.y - lastY);
    if (Math.abs(lastCmd) > 0.3 && mv < 0.3) stuck++; else stuck = 0;
    if (stuck >= 8 && escT <= 0) {
      escT = 10; escM = lastCmd > 0 ? -1 : 1; escR = Math.random() < 0.5 ? -1 : 1;
      stuck = 0; replanFlag = true;
    }
  }
  lastX = me.x; lastY = me.y;
}

function decide(s) {
  try {
    if (!inited) init(s);
    var me = s.self, en = s.enemies;
    if (!en || !en.length) return { move: 0, turn: 0 };
    maxSp = me.power === 'boost' ? 6 : 4;
    track(s);
    if (replanFlag || s.tick % 4 === 0 || !path) {
      startCell = cellOf(me.x, me.y);
      dijkstra(startCell);
      var T0 = pickTarget(s);
      replan(s, T0);
      replanFlag = false;
    }
    var T = en[0];
    for (var i = 0; i < en.length; i++) if (en[i].id === targetId) T = en[i];
    var nav = navAction(s, T);
    var act = dodge(s, nav);
    var g = gun(s, T, act);
    lastCmd = act[0];
    if (Math.abs(act[0]) > 0.2) moveSign = act[0] > 0 ? 1 : -1;
    return { move: act[0], turn: act[1], aim: g[0], fire: g[1] };
  } catch (err) {
    return { move: 0, turn: 0 };
  }
}
