// @name 千问Go
'use strict';

/*
 * 千问Go 坦克机器人
 * 核心策略：
 *  1) 每局读取 state.walls，重建 20px 导航栅格（墙体按车体半径外扩），保证绕墙不刮边；
 *  2) 用「从目标扩散的 BFS 距离场」增量寻路（每帧限额扩展，避免单帧超时），沿梯度走并做视线拉直；
 *  3) 炮塔独立瞄准，带速度预判的两点迭代提前量，只有确认有直射通路才开火；
 *  4) 每帧对全场子弹做弹道预判，横向闪避优先于一切移动意图；
 *  5) 有直射通路时侧移对枪，没视野时顺路捡道具。
 */

var PI = 3.141592653589793;
var TWO_PI = 6.283185307179586;

var R = 16.6;      // 车体半径（略放大留余量）
var BS = 19;       // 子弹速度 px/帧
var CELL = 20;     // 导航栅格边长
var NAV_PAD = 18;  // 墙体外扩（> 车体半径）

var FW = 1200, FH = 720;
var grid = null;   // {cw, ch, blocked}
var nav = null;    // BFS 距离场
var navPend = null; // 正在构建的新场
var navBorn = -999;
var mem = null;    // 本局记忆

/* ---------------------------- 基础工具 ---------------------------- */

function wrap(a) {
  a = a % TWO_PI;
  if (a > PI) a -= TWO_PI;
  else if (a < -PI) a += TWO_PI;
  return a;
}

function clamp(v, lo, hi) { return v < lo ? lo : (v > hi ? hi : v); }

function hyp(a, b) { return Math.sqrt(a * a + b * b); }

/* 线段与（外扩后的）矩形是否相交 */
function segRect(x1, y1, x2, y2, rx, ry, rw, rh, pad) {
  var minx = rx - pad, maxx = rx + rw + pad;
  var miny = ry - pad, maxy = ry + rh + pad;
  var dx = x2 - x1, dy = y2 - y1;
  var t0 = 0, t1 = 1, ta, tb, tt;

  if (dx > -1e-9 && dx < 1e-9) {
    if (x1 < minx || x1 > maxx) return false;
  } else {
    ta = (minx - x1) / dx; tb = (maxx - x1) / dx;
    if (ta > tb) { tt = ta; ta = tb; tb = tt; }
    if (ta > t0) t0 = ta;
    if (tb < t1) t1 = tb;
    if (t0 > t1) return false;
  }

  if (dy > -1e-9 && dy < 1e-9) {
    if (y1 < miny || y1 > maxy) return false;
  } else {
    ta = (miny - y1) / dy; tb = (maxy - y1) / dy;
    if (ta > tb) { tt = ta; ta = tb; tb = tt; }
    if (ta > t0) t0 = ta;
    if (tb < t1) t1 = tb;
    if (t0 > t1) return false;
  }
  return true;
}

/* 两点之间是否无遮挡 */
function clearLine(walls, x1, y1, x2, y2, pad) {
  var minx = (x1 < x2 ? x1 : x2) - pad, maxx = (x1 > x2 ? x1 : x2) + pad;
  var miny = (y1 < y2 ? y1 : y2) - pad, maxy = (y1 > y2 ? y1 : y2) + pad;
  for (var i = 0; i < walls.length; i++) {
    var w = walls[i];
    if (w[0] > maxx || w[0] + w[2] < minx || w[1] > maxy || w[1] + w[3] < miny) continue;
    if (segRect(x1, y1, x2, y2, w[0], w[1], w[2], w[3], pad)) return false;
  }
  return true;
}

/* 圆心到墙体最近距离是否大于 pad */
function ptNearWall(walls, x, y, pad) {
  for (var i = 0; i < walls.length; i++) {
    var w = walls[i];
    if (x < w[0] - pad || x > w[0] + w[2] + pad || y < w[1] - pad || y > w[1] + w[3] + pad) continue;
    var dx = x < w[0] ? w[0] - x : (x > w[0] + w[2] ? x - w[0] - w[2] : 0);
    var dy = y < w[1] ? w[1] - y : (y > w[1] + w[3] ? y - w[1] - w[3] : 0);
    if (hyp(dx, dy) < pad) return true;
  }
  return false;
}

function freeAt(walls, x, y, pad) {
  if (x < pad || y < pad || x > FW - pad || y > FH - pad) return false;
  return !ptNearWall(walls, x, y, pad);
}

/* ---------------------------- 导航栅格 ---------------------------- */

function buildGrid(walls, W, H) {
  var cw = Math.ceil(W / CELL), ch = Math.ceil(H / CELL);
  var list = walls.slice(0);
  // 用 4 条「场外大墙」代替边界，省掉一圈单独的循环
  list.push([-40, -40, W + 80, 40]);
  list.push([-40, H, W + 80, 40]);
  list.push([-40, -40, 40, H + 80]);
  list.push([W, -40, 40, H + 80]);
  return { cw: cw, ch: ch, blocked: new Uint8Array(cw * ch), list: list, wi: 0, ready: false };
}

/* 分帧把墙体刷进栅格，避免首帧计算量超标 */
function gridStep(budget) {
  if (!grid || grid.ready) return;
  var cw = grid.cw, ch = grid.ch, blocked = grid.blocked, list = grid.list;
  var done = 0, i, j, cx, cy, minx, maxx, miny, maxy, i0, i1, j0, j1, w;

  while (grid.wi < list.length && done < budget) {
    w = list[grid.wi++];
    done++;
    minx = w[0] - NAV_PAD; maxx = w[0] + w[2] + NAV_PAD;
    miny = w[1] - NAV_PAD; maxy = w[1] + w[3] + NAV_PAD;
    i0 = Math.floor(minx / CELL); if (i0 < 0) i0 = 0;
    i1 = Math.floor(maxx / CELL); if (i1 > cw - 1) i1 = cw - 1;
    j0 = Math.floor(miny / CELL); if (j0 < 0) j0 = 0;
    j1 = Math.floor(maxy / CELL); if (j1 > ch - 1) j1 = ch - 1;
    for (j = j0; j <= j1; j++) {
      cy = (j + 0.5) * CELL;
      if (cy < miny || cy > maxy) continue;
      for (i = i0; i <= i1; i++) {
        cx = (i + 0.5) * CELL;
        if (cx < minx || cx > maxx) continue;
        blocked[j * cw + i] = 1;
      }
    }
  }
  if (grid.wi >= list.length) grid.ready = true;
}

function initNav(gx, gy) {
  var cw = grid.cw, ch = grid.ch, n = cw * ch;
  var dist = new Int16Array(n);
  dist.fill(-1);
  var q = new Int32Array(n);
  var start = gy * cw + gx;

  if (grid.blocked[start]) {
    var bi = -1, bd = 1e9, di, dj, ni, nj, ii, dd;
    for (dj = -4; dj <= 4; dj++) {
      nj = gy + dj;
      if (nj < 0 || nj >= ch) continue;
      for (di = -4; di <= 4; di++) {
        ni = gx + di;
        if (ni < 0 || ni >= cw) continue;
        ii = nj * cw + ni;
        if (grid.blocked[ii]) continue;
        dd = di * di + dj * dj;
        if (dd < bd) { bd = dd; bi = ii; }
      }
    }
    if (bi < 0) return null;
    start = bi;
  }
  dist[start] = 0;
  q[0] = start;
  return { cw: cw, ch: ch, dist: dist, q: q, head: 0, tail: 1, done: false, gx: gx, gy: gy, wgx: gx, wgy: gy, fb: false };
}

/* 每帧只扩展有限节点，避免单帧超限 */
function stepNav(nv, budget) {
  var cw = nv.cw, ch = nv.ch, blocked = grid.blocked, dist = nv.dist, q = nv.q;
  var steps = 0, c, d, cx, cy, a, nd;

  while (nv.head < nv.tail && steps < budget) {
    c = q[nv.head++];
    steps++;
    d = dist[c];
    nd = d + 1;
    cx = c % cw;
    cy = (c - cx) / cw;
    if (cx > 0) { a = c - 1; if (!blocked[a] && dist[a] < 0) { dist[a] = nd; q[nv.tail++] = a; } }
    if (cx + 1 < cw) { a = c + 1; if (!blocked[a] && dist[a] < 0) { dist[a] = nd; q[nv.tail++] = a; } }
    if (cy > 0) { a = c - cw; if (!blocked[a] && dist[a] < 0) { dist[a] = nd; q[nv.tail++] = a; } }
    if (cy + 1 < ch) { a = c + cw; if (!blocked[a] && dist[a] < 0) { dist[a] = nd; q[nv.tail++] = a; } }
  }
  if (nv.head >= nv.tail) nv.done = true;
}

/* 返回朝目标（栅格）前进的方向角，未就绪返回 null */
function planDir(s, walls, gx, gy, tick) {
  if (!grid || !grid.ready) return null;
  var cw = grid.cw, ch = grid.ch;
  var gcx = clamp(Math.floor(gx / CELL), 0, cw - 1);
  var gcy = clamp(Math.floor(gy / CELL), 0, ch - 1);
  var ci0 = clamp(Math.floor(s.x / CELL), 0, cw - 1);
  var cj0 = clamp(Math.floor(s.y / CELL), 0, ch - 1);
  var myIdx = cj0 * cw + ci0;

  /* --- 增量重算：新场建好且覆盖到我方后再替换旧场 --- */
  var stale = !nav ||
    Math.abs(gcx - nav.wgx) + Math.abs(gcy - nav.wgy) > 6 ||
    (tick - navBorn > 80);

  if (stale) {
    if (!navPend || Math.abs(gcx - navPend.wgx) + Math.abs(gcy - navPend.wgy) > 6) {
      navPend = initNav(gcx, gcy);
      if (navPend) { navPend.wgx = gcx; navPend.wgy = gcy; }
    }
    if (navPend) {
      stepNav(navPend, 200);
      if (navPend.dist[myIdx] >= 0) {
        nav = navPend;
        navPend = null;
        navBorn = tick;
      } else if (navPend.done && !navPend.fb) {
        // 目标不可达：改以「离目标最近的已到达单元」为根
        var best = -1, bd0 = 1e18, i2, j2, e2;
        for (j2 = 0; j2 < ch; j2++) {
          for (i2 = 0; i2 < cw; i2++) {
            if (navPend.dist[j2 * cw + i2] < 0) continue;
            var dx0 = i2 - gcx, dy0 = j2 - gcy;
            e2 = dx0 * dx0 + dy0 * dy0;
            if (e2 < bd0) { bd0 = e2; best = j2 * cw + i2; }
          }
        }
        if (best >= 0) {
          var bx0 = best % cw, by0 = (best - bx0) / cw;
          var np = initNav(bx0, by0);
          if (np) { np.wgx = gcx; np.wgy = gcy; np.fb = true; navPend = np; }
          else { navPend = null; }
        } else {
          navPend = null;
        }
      }
    }
  }

  if (!nav) return null;

  var idx = myIdx;
  var d = nav.dist[idx];

  if (d < 0) {
    var bi = -1, bd = 1e9, di, dj, ni, nj, ii, dd;
    for (dj = -2; dj <= 2; dj++) {
      nj = cj + dj;
      if (nj < 0 || nj >= ch) continue;
      for (di = -2; di <= 2; di++) {
        ni = ci + di;
        if (ni < 0 || ni >= cw) continue;
        ii = nj * cw + ni;
        dd = nav.dist[ii];
        if (dd >= 0 && dd < bd) { bd = dd; bi = ii; }
      }
    }
    if (bi < 0) return null;
    idx = bi;
    d = bd;
  }

  var pts = [];
  var cur = idx, guard = 0, cx, cy, nxt;
  while (d > 0 && guard < 60) {
    cx = cur % cw;
    cy = (cur - cx) / cw;
    nxt = -1;
    if (cx > 0 && nav.dist[cur - 1] === d - 1) nxt = cur - 1;
    else if (cx + 1 < cw && nav.dist[cur + 1] === d - 1) nxt = cur + 1;
    else if (cy > 0 && nav.dist[cur - cw] === d - 1) nxt = cur - cw;
    else if (cy + 1 < ch && nav.dist[cur + cw] === d - 1) nxt = cur + cw;
    if (nxt < 0) break;
    cur = nxt;
    d--;
    guard++;
    pts.push(cur);
  }
  if (!pts.length) return null;

  var pick = Math.min(pts.length - 1, 5);
  var t2 = pts[pick];
  var tx = ((t2 % cw) + 0.5) * CELL;
  var ty = (((t2 - (t2 % cw)) / cw) + 0.5) * CELL;

  if (pick > 2 && !clearLine(walls, s.x, s.y, tx, ty, 15)) {
    pick = 2;
    t2 = pts[pick];
    tx = ((t2 % cw) + 0.5) * CELL;
    ty = (((t2 - (t2 % cw)) / cw) + 0.5) * CELL;
  }
  return Math.atan2(ty - s.y, tx - s.x);
}

/* ---------------------------- 行驶控制 ---------------------------- */

function drive(out, s, want, spd) {
  var diff = wrap(want - s.heading);

  if (diff > 2.05 || diff < -2.05) {
    // 目标在身后：倒车同时转体
    var d2 = wrap(want + PI - s.heading);
    out.turn = clamp(d2 / 0.17, -1, 1);
    out.move = -spd;
    return;
  }
  out.turn = clamp(diff / 0.17, -1, 1);
  var ad = diff < 0 ? -diff : diff;
  if (ad < 0.45) out.move = spd;
  else if (ad < 1.05) out.move = spd * 0.4;
  else out.move = 0;
}

/* ---------------------------- 主决策 ---------------------------- */

function decide(state) {
  var out = { move: 0, turn: 0, fire: false };
  try {
    var s = state.self;
    var walls = state.walls || [];
    var tick = state.tick | 0;
    var bullets = state.bullets || [];
    var items = state.items || [];
    FW = state.width || 1200;
    FH = state.height || 720;

    if (!mem || tick === 0 || !grid) {
      mem = { pe: {}, cx: s.x, cy: s.y, stuck: 0, rev: 0, side: 1 };
      grid = buildGrid(walls, FW, FH);
      nav = null;
      navPend = null;
      navBorn = -999;
    }
    if (grid && !grid.ready) gridStep(26);
    out.aim = s.aim;

    var enemies = state.enemies || [];
    if (!enemies.length) return out;

    /* --- 敌人速度估计（用于提前量） --- */
    var i, e, old, vx, vy;
    for (i = 0; i < enemies.length; i++) {
      e = enemies[i];
      old = mem.pe[e.id];
      vx = 0; vy = 0;
      if (old) {
        vx = clamp(e.x - old.x, -6, 6);
        vy = clamp(e.y - old.y, -6, 6);
      }
      mem.pe[e.id] = { x: e.x, y: e.y, vx: vx, vy: vy };
    }

    /* --- 选目标：最近的，其次看有没有直射通路 --- */
    var e1 = null, d1 = 1e18, e2 = null, d2v = 1e18;
    for (i = 0; i < enemies.length; i++) {
      e = enemies[i];
      var dd0 = hyp(e.x - s.x, e.y - s.y);
      if (dd0 < d1) { e2 = e1; d2v = d1; e1 = e; d1 = dd0; }
      else if (dd0 < d2v) { e2 = e; d2v = dd0; }
    }
    var tgt = e1, td = d1;
    var los = clearLine(walls, s.x, s.y, e1.x, e1.y, 2);
    if (!los && e2 && d2v < d1 + 240) {
      if (clearLine(walls, s.x, s.y, e2.x, e2.y, 2)) {
        tgt = e2; td = d2v; los = true;
      }
    }

    /* --- 炮塔瞄准（带提前量） --- */
    var info = mem.pe[tgt.id];
    vx = info ? info.vx : 0;
    vy = info ? info.vy : 0;
    var px = tgt.x, py = tgt.y;
    for (var k2 = 0; k2 < 3; k2++) {
      var tt = hyp(px - s.x, py - s.y) / BS;
      px = tgt.x + vx * tt;
      py = tgt.y + vy * tt;
    }
    var aimA = Math.atan2(py - s.y, px - s.x);
    out.aim = aimA;

    /* 必须沿「实际开火方向」检查通路：提前量点可能落在墙后，
       若只检查敌人当前位置，就会出现贴墙开炮、子弹立刻反弹打自己。
       开火点取「当前点」和「本帧前进后的点」双保险，并留 8px 余量。 */
    var px1 = s.x + Math.cos(s.heading) * 4, py1 = s.y + Math.sin(s.heading) * 4;
    var shotClear = clearLine(walls, s.x, s.y, px, py, 8) &&
                    clearLine(walls, px1, py1, px, py, 8);

    var tol = 0.012 + 10 / (td > 80 ? td : 80);
    out.fire = shotClear && Math.abs(wrap(aimA - s.aim)) < tol && td < 520;

    /* --- 子弹威胁评估 --- */
    var tb = null, tHit = 1e9, tPerp = 1e9, tRad = 17, tAlong = 0;
    for (i = 0; i < bullets.length; i++) {
      var b = bullets[i];
      var sp = hyp(b.vx, b.vy);
      if (sp < 1) continue;
      var rx = s.x - b.x, ry = s.y - b.y;
      var along = (rx * b.vx + ry * b.vy) / sp;
      if (along < -6) continue;
      var perp = Math.abs(rx * b.vy - ry * b.vx) / sp;
      var rad = 17 + (b.radius || 0);
      if (perp > rad + 30) continue;
      var tArr = along / sp;
      if (tArr > 18) continue;
      if (tArr < tHit) { tHit = tArr; tPerp = perp; tb = b; tRad = rad; tAlong = along; }
    }

    /* --- 卡住检测 --- */
    if (tick > 0 && (tick & 7) === 0) {
      if (hyp(s.x - mem.cx, s.y - mem.cy) < 6) mem.stuck++;
      else mem.stuck = 0;
      mem.cx = s.x;
      mem.cy = s.y;
      if (mem.stuck >= 2) {
        mem.stuck = 0;
        mem.rev = 10;
        mem.side = -mem.side;
        nav = null;
        navPend = null;
      }
    }

    if (mem.rev > 0) {
      mem.rev--;
      out.move = -1;
      out.turn = 0.5 * mem.side;
      return out;
    }

    /* --- 移动意图 --- */
    var want = 0, spd = 0, haveWant = false;

    if (tb) {
      var need = (tRad + 12) - tPerp;
      var can = 4.0 * (tHit > 1 ? tHit - 1 : 0);
      var urg = need / (can > 3 ? can : 3);
      if (urg > 0.05) {
        var sp2 = hyp(tb.vx, tb.vy);
        var rx2 = s.x - tb.x, ry2 = s.y - tb.y;
        var al2 = (rx2 * tb.vx + ry2 * tb.vy) / sp2;
        var ex2 = rx2 - al2 * tb.vx / sp2;
        var ey2 = ry2 - al2 * tb.vy / sp2;
        var pl = hyp(ex2, ey2);
        var base = pl > 0.6 ? Math.atan2(ey2, ex2) : Math.atan2(-tb.vy, tb.vx) * mem.side;
        var cands = [0, 0.8, -0.8, 1.6, -1.6];
        for (var ci2 = 0; ci2 < cands.length; ci2++) {
          var a2 = base + cands[ci2];
          if (freeAt(walls, s.x + Math.cos(a2) * 46, s.y + Math.sin(a2) * 46, NAV_PAD)) {
            want = a2;
            spd = 1;
            haveWant = true;
            break;
          }
        }
      }
    }

    if (!haveWant && los && td > 80 && td < 450) {
      // 近距离对枪侧移
      var ax = Math.atan2(tgt.y - s.y, tgt.x - s.x);
      var c1 = ax + 1.5708 * mem.side;
      if (!freeAt(walls, s.x + Math.cos(c1) * 42, s.y + Math.sin(c1) * 42, NAV_PAD)) {
        mem.side = -mem.side;
        c1 = ax + 1.5708 * mem.side;
      }
      if (freeAt(walls, s.x + Math.cos(c1) * 42, s.y + Math.sin(c1) * 42, NAV_PAD)) {
        want = c1;
        spd = 0.9;
      } else {
        spd = 0;
      }
      haveWant = true;
    }

    if (!haveWant) {
      var gx = tgt.x, gy = tgt.y;
      if (!los) {
        // 没视野时顺路捡道具
        var bi2 = null, bd2 = 1e9;
        for (i = 0; i < items.length; i++) {
          var it = items[i];
          var di3 = hyp(it.x - s.x, it.y - s.y);
          if (di3 < 300 && di3 < bd2 && clearLine(walls, s.x, s.y, it.x, it.y, 2)) {
            bd2 = di3;
            bi2 = it;
          }
        }
        if (bi2 && bd2 < td * 0.8) { gx = bi2.x; gy = bi2.y; }
      }
      var nd = planDir(s, walls, gx, gy, tick);
      if (nd !== null) {
        // 蛇形机动：向前压的同时左右摆动，降低被远距离命中的概率
        var wav = Math.sin(tick * 0.08) * 0.5;
        var wd = nd + wav;
        if (freeAt(walls, s.x + Math.cos(wd) * 48, s.y + Math.sin(wd) * 48, NAV_PAD)) want = wd;
        else want = nd;
        spd = 1;
      } else {
        // 路径未就绪时只做局部试探，避免直接撞墙
        var gg = Math.atan2(gy - s.y, gx - s.x);
        want = gg;
        spd = freeAt(walls, s.x + Math.cos(gg) * 40, s.y + Math.sin(gg) * 40, NAV_PAD) ? 0.7 : 0;
      }
      haveWant = true;
    }

    if (haveWant && spd > 0) drive(out, s, want, spd);
    else { out.move = 0; out.turn = 0; }

    return out;
  } catch (err) {
    return { move: 0, turn: 0, aim: state && state.self ? state.self.aim : 0, fire: false };
  }
}
