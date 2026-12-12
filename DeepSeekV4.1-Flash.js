// @name 小代码酱
// 坦克竞技场机器人：迷宫寻路 / 弹道预演 / 子弹闪避 / 道具争夺
// 单文件，无外部依赖，只依赖 decide(state) 的同步调用。

var TAU = 6.283185307179586;
var PI = 3.141592653589793;
var R = 16;          // 坦克半径
var BSPD = 19;       // 子弹每帧位移
var TURN_MAX = 0.17; // 车身每帧最大转角
var AIM_MAX = 0.25;  // 炮塔每帧最大转角
var CS = 16;         // 导航格边长
var HF = 13;         // 子弹未来预测帧数
var MAXB = 16;       // 最多预测多少颗子弹

/* ---------------- 全局状态 ---------------- */
var W = null;                 // 世界缓存
var eMem = {};                // 敌人运动记忆 id -> {x,y,vx,vy,t}

var bPaths = new Float32Array(MAXB * HF * 2);
var bOff = new Int32Array(MAXB);
var bRad = new Float32Array(MAXB);
var bCount = 0;

var simBuf = new Float32Array(HF * 2);
var hI = null;
var hF = null;

var pathArr = [];
var pathIdx = 0;
var planGX = -1;
var planGY = -1;
var planTick = -99999;

var wpX = 0;
var wpY = 0;
var wpOK = false;

var lastPX = 0;
var lastPY = 0;
var lastMove = 0;
var lastTurn = 0;
var stall = 0;
var escapeUntil = -1;
var escapeSign = 1;

var castBudget = 0;
var cSelfRisk = false;
var gBR = 0;

var tX = new Float32Array(8);
var tY = new Float32Array(8);
var tVX = new Float32Array(8);
var tVY = new Float32Array(8);
var tAX = new Float32Array(8);
var tAY = new Float32Array(8);
var tN = 0;

var ordIdx = new Int32Array(8);
var ordD = new Float32Array(8);

var TURNS = [-1, -0.45, 0, 0.45, 1];
var MOVES = [-1, 0, 1];

/* ---------------- 基础工具 ---------------- */
function wrapAngle(a) {
  a = a % TAU;
  if (a > PI) a -= TAU;
  else if (a < -PI) a += TAU;
  return a;
}

function clamp(v, lo, hi) { return v < lo ? lo : (v > hi ? hi : v); }

/* ---------------- 世界：墙体哈希 + 导航格 ---------------- */
function buildWorld(state) {
  var w = state.width || 1200;
  var h = state.height || 720;
  var walls = state.walls || [];
  var gw = Math.ceil(w / CS);
  var gh = Math.ceil(h / CS);
  var n = gw * gh;
  var wd = {
    w: w, h: h, walls: walls, gw: gw, gh: gh,
    head: new Int32Array(n),
    wid: [],
    nxt: [],
    blocked: new Uint8Array(n),
    gs: new Float32Array(n),
    came: new Int32Array(n),
    seen: new Int32Array(n),
    closed: new Int32Array(n),
    stamp: 0
  };
  var i, cx, cy;
  for (i = 0; i < n; i++) wd.head[i] = -1;

  /* 墙体 -> 网格哈希 */
  for (i = 0; i < walls.length; i++) {
    var wa = walls[i];
    var hx0 = Math.max(0, Math.floor(wa[0] / CS));
    var hx1 = Math.min(gw - 1, Math.floor((wa[0] + wa[2]) / CS));
    var hy0 = Math.max(0, Math.floor(wa[1] / CS));
    var hy1 = Math.min(gh - 1, Math.floor((wa[1] + wa[3]) / CS));
    for (cy = hy0; cy <= hy1; cy++) {
      for (cx = hx0; cx <= hx1; cx++) {
        var c = cy * gw + cx;
        wd.wid.push(i);
        wd.nxt.push(wd.head[c]);
        wd.head[c] = wd.wid.length - 1;
      }
    }
  }

  /* 障碍格：格心半径 R+1 内碰到墙就算堵 */
  var pad = R + 1;
  var pad2 = pad * pad;
  for (i = 0; i < walls.length; i++) {
    var wb = walls[i];
    var ax0 = Math.max(0, Math.floor((wb[0] - pad) / CS));
    var ax1 = Math.min(gw - 1, Math.floor((wb[0] + wb[2] + pad) / CS));
    var ay0 = Math.max(0, Math.floor((wb[1] - pad) / CS));
    var ay1 = Math.min(gh - 1, Math.floor((wb[1] + wb[3] + pad) / CS));
    var bx1 = wb[0] + wb[2], by1 = wb[1] + wb[3];
    for (cy = ay0; cy <= ay1; cy++) {
      for (cx = ax0; cx <= ax1; cx++) {
        var px = cx * CS + CS * 0.5;
        var py = cy * CS + CS * 0.5;
        var dx = wb[0] - px;
        if (dx < 0) dx = px > bx1 ? px - bx1 : 0;
        var dy = wb[1] - py;
        if (dy < 0) dy = py > by1 ? py - by1 : 0;
        if (dx * dx + dy * dy < pad2) wd.blocked[cy * gw + cx] = 1;
      }
    }
  }

  /* 场地边框占一圈 */
  for (cx = 0; cx < gw; cx++) { wd.blocked[cx] = 1; wd.blocked[(gh - 1) * gw + cx] = 1; }
  for (cy = 0; cy < gh; cy++) { wd.blocked[cy * gw] = 1; wd.blocked[cy * gw + gw - 1] = 1; }

  hI = new Int32Array(n * 4 + 16);
  hF = new Float32Array(n * 4 + 16);
  return wd;
}

/* 点是否在墙里，返回墙下标或 -1 */
function hitWallIdx(wd, x, y) {
  var cx = (x / CS) | 0;
  var cy = (y / CS) | 0;
  if (cx < 0 || cy < 0 || cx >= wd.gw || cy >= wd.gh) return -1;
  var e = wd.head[cy * wd.gw + cx];
  while (e >= 0) {
    var wi = wd.wid[e];
    var wa = wd.walls[wi];
    if (x >= wa[0] && x <= wa[0] + wa[2] && y >= wa[1] && y <= wa[1] + wa[3]) return wi;
    e = wd.nxt[e];
  }
  return -1;
}

function blockedAt(wd, x, y) {
  var cx = (x / CS) | 0;
  var cy = (y / CS) | 0;
  if (cx < 0 || cy < 0 || cx >= wd.gw || cy >= wd.gh) return 1;
  return wd.blocked[cy * wd.gw + cx];
}

function cellOfPt(wd, x, y) {
  var cx = clamp((x / CS) | 0, 0, wd.gw - 1);
  var cy = clamp((y / CS) | 0, 0, wd.gh - 1);
  return cy * wd.gw + cx;
}

function clearLine(wd, x0, y0, x1, y1, step) {
  var dx = x1 - x0, dy = y1 - y0;
  var len = Math.sqrt(dx * dx + dy * dy);
  var n = Math.ceil(len / step);
  if (n < 1) return true;
  for (var i = 1; i < n; i++) {
    var t = i / n;
    if (blockedAt(wd, x0 + dx * t, y0 + dy * t)) return false;
  }
  return true;
}

function nearestFreeCell(wd, px, py) {
  var gw = wd.gw, gh = wd.gh;
  var cx = clamp((px / CS) | 0, 0, gw - 1);
  var cy = clamp((py / CS) | 0, 0, gh - 1);
  if (!wd.blocked[cy * gw + cx]) return cy * gw + cx;
  for (var r = 1; r <= 7; r++) {
    for (var dy = -r; dy <= r; dy++) {
      for (var dx = -r; dx <= r; dx++) {
        var ax = dx < 0 ? -dx : dx;
        var ay = dy < 0 ? -dy : dy;
        if ((ax > ay ? ax : ay) !== r) continue;
        var nx = cx + dx, ny = cy + dy;
        if (nx < 0 || ny < 0 || nx >= gw || ny >= gh) continue;
        if (!wd.blocked[ny * gw + nx]) return ny * gw + nx;
      }
    }
  }
  return -1;
}

/* ---------------- 敌人运动记忆 ---------------- */
function updateMem(enemies, tick) {
  for (var i = 0; i < enemies.length; i++) {
    var e = enemies[i];
    var m = eMem[e.id];
    if (!m) { eMem[e.id] = { x: e.x, y: e.y, vx: 0, vy: 0, ax: 0, ay: 0, t: tick }; continue; }
    var dt = tick - m.t;
    if (dt <= 0) continue;
    if (dt > 4) { m.x = e.x; m.y = e.y; m.vx = 0; m.vy = 0; m.ax = 0; m.ay = 0; m.t = tick; continue; }
    var nvx = (e.x - m.x) / dt, nvy = (e.y - m.y) / dt;
    var ax = (nvx - m.vx) * 0.5, ay = (nvy - m.vy) * 0.5;
    if (ax > 0.7) ax = 0.7; else if (ax < -0.7) ax = -0.7;
    if (ay > 0.7) ay = 0.7; else if (ay < -0.7) ay = -0.7;
    m.ax = m.ax * 0.6 + ax * 0.4;
    m.ay = m.ay * 0.6 + ay * 0.4;
    m.vx = m.vx * 0.45 + nvx * 0.55;
    m.vy = m.vy * 0.45 + nvy * 0.55;
    m.x = e.x; m.y = e.y; m.t = tick;
  }
}

function sortEnemies(self, enemies) {
  var n = enemies.length < 8 ? enemies.length : 8;
  var i, j;
  for (i = 0; i < n; i++) {
    var e = enemies[i];
    var dx = e.x - self.x, dy = e.y - self.y;
    ordIdx[i] = i;
    ordD[i] = Math.sqrt(dx * dx + dy * dy);
  }
  for (i = 1; i < n; i++) {
    var ii = ordIdx[i], dd = ordD[i];
    j = i - 1;
    while (j >= 0 && ordD[j] > dd) { ordIdx[j + 1] = ordIdx[j]; ordD[j + 1] = ordD[j]; j--; }
    ordIdx[j + 1] = ii;
    ordD[j + 1] = dd;
  }
  return n;
}

/* ---------------- 子弹未来轨迹 ---------------- */
function predictBullet(wd, bx, by, vx, vy, frames, off) {
  var sp = Math.sqrt(vx * vx + vy * vy);
  if (!(sp > 0.001)) { sp = BSPD; vx = BSPD; vy = 0; }
  var ux = vx / sp, uy = vy / sp;
  var step = sp / 5;
  var x = bx, y = by;
  var mpW = wd.w - 1, mpH = wd.h - 1;
  var o = off;
  for (var f = 0; f < frames; f++) {
    for (var s = 0; s < 5; s++) {
      var nx = x + ux * step, ny = y + uy * step;
      if (nx < 1) { nx = 2 - nx; ux = -ux; }
      else if (nx > mpW) { nx = 2 * mpW - nx; ux = -ux; }
      if (ny < 1) { ny = 2 - ny; uy = -uy; }
      else if (ny > mpH) { ny = 2 * mpH - ny; uy = -uy; }
      var wi = hitWallIdx(wd, nx, ny);
      if (wi >= 0) {
        var wa = wd.walls[wi];
        var txe = -1e18, tye = -1e18;
        if (ux > 1e-9) txe = (wa[0] - x) / ux;
        else if (ux < -1e-9) txe = (wa[0] + wa[2] - x) / ux;
        if (uy > 1e-9) tye = (wa[1] - y) / uy;
        else if (uy < -1e-9) tye = (wa[1] + wa[3] - y) / uy;
        var te = txe > tye ? txe : tye;
        if (!(te >= 0)) te = 0;
        if (te > 1) te = 1;
        var ex0 = x + ux * te, ey0 = y + uy * te;
        if (txe > tye) ux = -ux; else uy = -uy;
        nx = ex0 + ux * 0.2;
        ny = ey0 + uy * 0.2;
      }
      x = nx; y = ny;
    }
    bPaths[o] = x;
    bPaths[o + 1] = y;
    o += 2;
  }
}

function buildBulletPredictions(self, bullets) {
  bCount = 0;
  var sx = self.x, sy = self.y;
  for (var i = 0; i < bullets.length && bCount < MAXB; i++) {
    var b = bullets[i];
    var dx = b.x - sx, dy = b.y - sy;
    if (dx * dx + dy * dy > 2560000) continue; // 1600px 外先不管
    var off = bCount * HF * 2;
    predictBullet(W, b.x, b.y, b.vx, b.vy, HF, off);
    bOff[bCount] = off;
    bRad[bCount] = R + (b.radius || 0) + 9;
    bCount++;
  }
}

/* ---------------- 弹道预演 ---------------- */
function castShot(sx, sy, ang, maxF, nTgt) {
  cSelfRisk = false;
  if (castBudget <= 0) { cSelfRisk = true; return 0; }
  castBudget--;
  var selfR2 = 24 + gBR;
  selfR2 = selfR2 * selfR2;
  var hitR = 22 + gBR;
  var hitR2 = hitR * hitR;
  var ux = Math.cos(ang), uy = Math.sin(ang);
  var step = BSPD / 5;
  var x = sx, y = sy;
  var bounced = false;
  var bounces = 0;
  var mpW = W.w - 1, mpH = W.h - 1;
  cSelfRisk = false;
  for (var f = 1; f <= maxF; f++) {
    for (var s = 0; s < 5; s++) {
      var nx = x + ux * step, ny = y + uy * step;
      if (nx < 1) { nx = 2 - nx; ux = -ux; bounced = true; }
      else if (nx > mpW) { nx = 2 * mpW - nx; ux = -ux; bounced = true; }
      if (ny < 1) { ny = 2 - ny; uy = -uy; bounced = true; }
      else if (ny > mpH) { ny = 2 * mpH - ny; uy = -uy; bounced = true; }
      var wi = hitWallIdx(W, nx, ny);
      if (wi >= 0) {
        var wa = W.walls[wi];
        var txe = -1e18, tye = -1e18;
        if (ux > 1e-9) txe = (wa[0] - x) / ux;
        else if (ux < -1e-9) txe = (wa[0] + wa[2] - x) / ux;
        if (uy > 1e-9) tye = (wa[1] - y) / uy;
        else if (uy < -1e-9) tye = (wa[1] + wa[3] - y) / uy;
        var te = txe > tye ? txe : tye;
        if (!(te >= 0)) te = 0;
        if (te > 1) te = 1;
        var ex0 = x + ux * te, ey0 = y + uy * te;
        if (txe > tye) ux = -ux; else uy = -uy;
        nx = ex0 + ux * 0.2;
        ny = ey0 + uy * 0.2;
        bounced = true;
        bounces++;
        if (bounces > 2) { cSelfRisk = true; return 0; }
      }
      x = nx; y = ny;
      if (bounced) {
        var rx = x - sx, ry = y - sy;
        if (rx * rx + ry * ry < selfR2) { cSelfRisk = true; return 0; }
      }
    }
    for (var i = 0; i < nTgt; i++) {
      var tx = tX[i] + tVX[i] * f + tAX[i] * f * f;
      var ty = tY[i] + tVY[i] * f + tAY[i] * f * f;
      var dx = x - tx, dy = y - ty;
      if (dx * dx + dy * dy < hitR2) return f;
    }
  }
  return 0;
}

/* 提前量：求解 |e + v t - s| = sp * t */
function interceptT(dx, dy, vx, vy, sp) {
  var a = vx * vx + vy * vy - sp * sp;
  var b = 2 * (dx * vx + dy * vy);
  var c = dx * dx + dy * dy;
  if (Math.abs(a) < 1e-6) {
    if (Math.abs(b) < 1e-6) return c > 0 ? Math.sqrt(c) / sp : -1;
    var t0 = -c / b;
    return t0 > 0 ? t0 : -1;
  }
  var disc = b * b - 4 * a * c;
  if (disc < 0) return -1;
  var sq = Math.sqrt(disc);
  var t1 = (-b - sq) / (2 * a);
  var t2 = (-b + sq) / (2 * a);
  var best = -1;
  if (t1 > 0) best = t1;
  if (t2 > 0 && (best < 0 || t2 < best)) best = t2;
  return best;
}

/* 镜像法找一反弹射角度 */
function tryMirror(self, e) {
  var sx = self.x, sy = self.y;
  var ex = e.x, ey = e.y;
  var m = eMem[e.id];
  var vx = m ? m.vx : 0, vy = m ? m.vy : 0;
  var ax = m ? m.ax : 0, ay = m ? m.ay : 0;
  var walls = W.walls;
  var best = -1e9, bestA = 0, tries = 0;
  for (var i = 0; i < walls.length && tries < 8; i++) {
    var wa = walls[i];
    var cwx = wa[0] + wa[2] * 0.5, cwy = wa[1] + wa[3] * 0.5;
    var dd = Math.abs(cwx - sx) + Math.abs(cwy - sy);
    if (dd > 520) continue;
    if (wa[2] <= 12) {
      for (var k = 0; k < 2; k++) {
        var fx = k === 0 ? wa[0] : wa[0] + wa[2];
        var mx = 2 * fx - ex, my = ey;
        var den = mx - sx;
        if (Math.abs(den) < 1e-6) continue;
        var t = (fx - sx) / den;
        if (!(t > 0.05 && t < 0.95)) continue;
        var cy2 = sy + (my - sy) * t;
        if (cy2 < wa[1] - 3 || cy2 > wa[1] + wa[3] + 3) continue;
        var ang = Math.atan2(my - sy, mx - sx);
        tX[0] = ex; tY[0] = ey; tVX[0] = vx; tVY[0] = vy; tAX[0] = ax * 0.5; tAY[0] = ay * 0.5;
        tries++;
        var hf = castShot(sx, sy, ang, 62, 1);
        if (hf > 0) {
          var sc = 2600 - hf * 10 - Math.abs(wrapAngle(ang - self.aim)) * 40;
          if (sc > best) { best = sc; bestA = ang; }
        }
      }
    }
    if (wa[3] <= 12) {
      for (var k2 = 0; k2 < 2; k2++) {
        var fy = k2 === 0 ? wa[1] : wa[1] + wa[3];
        var my2 = 2 * fy - ey, mx2 = ex;
        var den2 = my2 - sy;
        if (Math.abs(den2) < 1e-6) continue;
        var t2 = (fy - sy) / den2;
        if (!(t2 > 0.05 && t2 < 0.95)) continue;
        var cx2 = sx + (mx2 - sx) * t2;
        if (cx2 < wa[0] - 3 || cx2 > wa[0] + wa[2] + 3) continue;
        var ang2 = Math.atan2(my2 - sy, mx2 - sx);
        tX[0] = ex; tY[0] = ey; tVX[0] = vx; tVY[0] = vy; tAX[0] = ax * 0.5; tAY[0] = ay * 0.5;
        tries++;
        var hf2 = castShot(sx, sy, ang2, 62, 1);
        if (hf2 > 0) {
          var sc2 = 2600 - hf2 * 10 - Math.abs(wrapAngle(ang2 - self.aim)) * 40;
          if (sc2 > best) { best = sc2; bestA = ang2; }
        }
      }
    }
  }
  return best > -1e8 ? bestA : null;
}

/* 炮口是否被墙堵住（炮口在车身外 18px） */
function muzzleClear(sx, sy, ang) {
  var ux = Math.cos(ang), uy = Math.sin(ang);
  for (var d = 8; d <= 32; d += 6) {
    if (hitWallIdx(W, sx + ux * d, sy + uy * d) >= 0) return false;
  }
  return true;
}

/* 开火决策 */
function pickShot(self, enemies, px, py) {
  var sx = px, sy = py, sa = self.aim;
  var n = enemies.length;
  if (n === 0) return null;
  castBudget = 16;
  gBR = (self.power === 'big' && (self.powerLeft | 0) > 0) ? 10 : 0;
  var spread = (self.power === 'spread' && (self.powerLeft | 0) > 0);

  /* 1) 当前炮口方向能否立刻命中 */
  tN = 0;
  for (var i = 0; i < n && tN < 8; i++) {
    var e0 = enemies[i];
    var m0 = eMem[e0.id];
    tX[tN] = e0.x; tY[tN] = e0.y;
    tVX[tN] = m0 ? m0.vx : 0; tVY[tN] = m0 ? m0.vy : 0; tAX[tN] = m0 ? m0.ax * 0.5 : 0; tAY[tN] = m0 ? m0.ay * 0.5 : 0;
    tN++;
  }
  if (muzzleClear(sx, sy, sa)) {
    var hmain = castShot(sx, sy, sa, 100, tN);
    var safe = !cSelfRisk;
    if (safe && spread) {
      castShot(sx, sy, sa - 0.2, 100, tN);
      if (cSelfRisk) safe = false;
      castShot(sx, sy, sa + 0.2, 100, tN);
      if (cSelfRisk) safe = false;
    }
    if (hmain > 0 && safe) return { angle: sa, fire: true };
  }

  /* 2) 直射提前量 */
  var cnt = sortEnemies(self, enemies);
  var tryN = cnt < 2 ? cnt : 2;
  var bestS = -1e18, bestA = 0, found = false;
  var kk, q;
  for (kk = 0; kk < tryN; kk++) {
    var e = enemies[ordIdx[kk]];
    var d = ordD[kk];
    var m = eMem[e.id];
    var vx = m ? m.vx : 0, vy = m ? m.vy : 0;
    var eax = m ? m.ax : 0, eay = m ? m.ay : 0;
    var t0 = interceptT(e.x - sx, e.y - sy, vx, vy, BSPD);
    if (!(t0 > 0)) t0 = d / BSPD;
    for (q = 0; q < 3; q++) {
      var kf = q === 0 ? 0.85 : (q === 1 ? 1.0 : 1.18);
      var tt = t0 * kf;
      if (tt > 30) tt = 30;
      var ax = e.x + vx * tt + eax * tt * tt * 0.5;
      var ay = e.y + vy * tt + eay * tt * tt * 0.5;
      var ang = Math.atan2(ay - sy, ax - sx);
      tX[0] = e.x; tY[0] = e.y; tVX[0] = vx; tVY[0] = vy; tAX[0] = eax * 0.5; tAY[0] = eay * 0.5;
      var hf = castShot(sx, sy, ang, 55, 1);
      if (hf > 0) {
        var sc = 3000 - hf * 12 - d * 0.9 - Math.abs(wrapAngle(ang - sa)) * 150;
        if (sc > bestS) { bestS = sc; bestA = ang; found = true; }
      }
    }
  }

  /* 3) 反弹球 */
  if (!found && cnt > 0) {
    var mir = tryMirror(self, enemies[ordIdx[0]]);
    if (mir !== null) { bestA = mir; found = true; }
  }

  if (found) return { angle: bestA, fire: false };

  /* 4) 预瞄最近敌人 */
  var e2 = enemies[ordIdx[0]];
  var m2 = eMem[e2.id];
  var t3 = Math.min(ordD[0] / BSPD, 22);
  var ang2 = Math.atan2(e2.y + (m2 ? m2.vy : 0) * t3 - sy, e2.x + (m2 ? m2.vx : 0) * t3 - sx);
  return { angle: ang2, fire: false };
}

/* ---------------- 目标点 ---------------- */
function itemValue(type, self) {
  var cur = self.power || '';
  var k = 1;
  if (cur === type && (self.powerLeft | 0) > 1) k = 0.3;
  if (type === 'shield') return 3.2 * k;
  if (type === 'rapid') return 2.6 * k;
  if (type === 'big') return 2.4 * k;
  if (type === 'boost') return 1.8 * k;
  if (type === 'spread') return 1.4 * k;
  return 0.5;
}

function chooseGoal(self, enemies, items, tick) {
  var i;
  var rush = tick > 1350;
  var be = null, bd = 1e18;
  for (i = 0; i < enemies.length; i++) {
    var e = enemies[i];
    var ex = e.x - self.x, ey = e.y - self.y;
    var d2 = ex * ex + ey * ey;
    if (d2 < bd) { bd = d2; be = e; }
  }
  if (be) bd = Math.sqrt(bd);

  var bi = null, bv = -1e18;
  for (i = 0; i < items.length && !rush; i++) {
    var it = items[i];
    var dx = it.x - self.x, dy = it.y - self.y;
    var d = Math.sqrt(dx * dx + dy * dy);
    if (d > 620) continue;
    var v = itemValue(it.type, self);
    var sc = v * 1000 - d * 1.6;
    if (be && d > bd * 0.75 + 120) sc -= (v >= 2.5 ? 500 : 1600);
    if (sc > bv) { bv = sc; bi = it; }
  }
  if (bi && bv > 400) return { x: bi.x, y: bi.y };

  if (!be) return { x: self.x, y: self.y };

  if (bd < 190 && !rush) {
    var base = Math.atan2(self.y - be.y, self.x - be.x);
    var spin = ((tick / 47) | 0) % 2 ? 0.85 : -0.85;
    return { x: self.x + Math.cos(base + spin) * 170, y: self.y + Math.sin(base + spin) * 170 };
  }
  return { x: be.x, y: be.y };
}

/* ---------------- A* ---------------- */
function astar(sx, sy, gx, gy) {
  var wd = W, gw = wd.gw;
  var stamp = ++wd.stamp;
  var gs = wd.gs, came = wd.came, seen = wd.seen, closed = wd.closed, blocked = wd.blocked;
  var start = sy * gw + sx, goal = gy * gw + gx;
  if (blocked[start] || blocked[goal]) return null;
  if (start === goal) return [goal];
  var hn = 0;
  seen[start] = stamp; gs[start] = 0; came[start] = -1;
  hn = 1; hI[1] = start; hF[1] = 0;
  var expanded = 0;
  var bestNode = start, bestH = 1e18;
  while (hn > 0) {
    var cur = hI[1];
    hI[1] = hI[hn]; hF[1] = hF[hn]; hn--;
    var k = 1;
    while (k * 2 <= hn) {
      var l = k * 2, r = l + 1, mm = k;
      if (hF[l] < hF[mm]) mm = l;
      if (r <= hn && hF[r] < hF[mm]) mm = r;
      if (mm === k) break;
      var ti = hI[k], tf = hF[k];
      hI[k] = hI[mm]; hF[k] = hF[mm];
      hI[mm] = ti; hF[mm] = tf;
      k = mm;
    }
    if (closed[cur] === stamp) continue;
    closed[cur] = stamp;
    var hcx = cur % gw, hcy = (cur / gw) | 0;
    var hxx = hcx - gx, hyy = hcy - gy;
    if (hxx < 0) hxx = -hxx;
    if (hyy < 0) hyy = -hyy;
    var hv = hxx > hyy ? hxx : hyy;
    if (hv < bestH) { bestH = hv; bestNode = cur; }
    if (cur === goal) break;
    expanded++;
    if (expanded > 700) break;
    var cx = cur % gw, cy = (cur / gw) | 0;
    var g0 = gs[cur];
    for (var ddy = -1; ddy <= 1; ddy++) {
      for (var ddx = -1; ddx <= 1; ddx++) {
        if (ddx === 0 && ddy === 0) continue;
        var nx = cx + ddx, ny = cy + ddy;
        if (nx < 0 || ny < 0 || nx >= gw || ny >= wd.gh) continue;
        var ni = ny * gw + nx;
        if (blocked[ni]) continue;
        if (ddx !== 0 && ddy !== 0) {
          if (blocked[cy * gw + nx] || blocked[ny * gw + cx]) continue;
        }
        var ng = g0 + ((ddx !== 0 && ddy !== 0) ? 1.4143 : 1);
        if (seen[ni] !== stamp || ng < gs[ni]) {
          seen[ni] = stamp;
          gs[ni] = ng;
          came[ni] = cur;
          var hx = nx - gx, hy = ny - gy;
          if (hx < 0) hx = -hx;
          if (hy < 0) hy = -hy;
          hn++;
          hI[hn] = ni;
          hF[hn] = ng + (hx > hy ? hx + 0.41 * hy : hy + 0.41 * hx);
          var kk = hn;
          while (kk > 1) {
            var pp = kk >> 1;
            if (hF[pp] <= hF[kk]) break;
            var a1 = hI[pp], a2 = hF[pp];
            hI[pp] = hI[kk]; hF[pp] = hF[kk];
            hI[kk] = a1; hF[kk] = a2;
            kk = pp;
          }
        }
      }
    }
  }
  var endNode = (closed[goal] === stamp) ? goal : bestNode;
  if (endNode === start) return null;
  var path = [];
  var c = endNode;
  var guard = 0;
  while (c !== -1 && guard++ < 4000) { path.push(c); c = came[c]; }
  path.reverse();
  return path;
}

function ensurePath(self, gx, gy, tick) {
  var need = false;
  if (pathArr.length === 0 || pathIdx >= pathArr.length) need = (tick - planTick) > 16;
  else if (Math.abs(gx - planGX) + Math.abs(gy - planGY) > 90) need = true;
  else if (tick - planTick > 25) need = true;
  if (!need) return;
  planGX = gx; planGY = gy; planTick = tick; pathIdx = 0;
  var sCell = nearestFreeCell(W, self.x, self.y);
  var gCell = nearestFreeCell(W, gx, gy);
  if (sCell < 0 || gCell < 0) { pathArr = []; return; }
  var p = astar(sCell % W.gw, (sCell / W.gw) | 0, gCell % W.gw, (gCell / W.gw) | 0);
  pathArr = p ? p : [];
}

function nextWaypoint(self) {
  wpOK = false;
  var n = pathArr.length;
  if (n === 0) return false;
  var gw = W.gw;
  while (pathIdx < n) {
    var c = pathArr[pathIdx];
    var px = (c % gw) * CS + CS * 0.5;
    var py = ((c / gw) | 0) * CS + CS * 0.5;
    var dx = px - self.x, dy = py - self.y;
    if (dx * dx + dy * dy < 676) pathIdx++;
    else break;
  }
  if (pathIdx >= n) return false;
  var lim = pathIdx + 9;
  if (lim > n - 1) lim = n - 1;
  var bx = 0, by = 0, ok = false;
  for (var i = pathIdx; i <= lim; i++) {
    var c2 = pathArr[i];
    var qx = (c2 % gw) * CS + CS * 0.5;
    var qy = ((c2 / gw) | 0) * CS + CS * 0.5;
    if (clearLine(W, self.x, self.y, qx, qy, 18)) { bx = qx; by = qy; ok = true; }
    else break;
  }
  if (!ok) {
    var c3 = pathArr[pathIdx];
    bx = (c3 % gw) * CS + CS * 0.5;
    by = ((c3 / gw) | 0) * CS + CS * 0.5;
  }
  wpX = bx; wpY = by; wpOK = true;
  return true;
}

/* ---------------- 移动评估 ---------------- */
function evalMove(self, turn, move, wantA, speed) {
  var x = self.x, y = self.y, h = self.heading;
  var wallHits = 0;
  var f, i;
  for (f = 0; f < HF; f++) {
    h += turn * TURN_MAX;
    var nx = x + Math.cos(h) * speed * move;
    var ny = y + Math.sin(h) * speed * move;
    if (blockedAt(W, nx, ny)) { nx = x; ny = y; wallHits++; }
    x = nx; y = ny;
    simBuf[f * 2] = x;
    simBuf[f * 2 + 1] = y;
  }
  var sc = -wallHits * 80;
  for (i = 0; i < bCount; i++) {
    var off = bOff[i];
    var rr = bRad[i];
    var r2 = rr * rr;
    var mn = 1e18;
    for (f = 0; f < HF; f++) {
      var dx = bPaths[off + f * 2] - simBuf[f * 2];
      var dy = bPaths[off + f * 2 + 1] - simBuf[f * 2 + 1];
      var dd = dx * dx + dy * dy;
      if (dd < mn) mn = dd;
    }
    if (mn < r2) sc -= 3200 * (1 - mn / r2) + 1000;
  }
  var ax = x - self.x, ay = y - self.y;
  sc += (ax * Math.cos(wantA) + ay * Math.sin(wantA)) * 5.0;
  sc += Math.cos(h - wantA) * 25;
  if (move !== 0) sc += 3;
  if (turn === lastTurn && move === lastMove) sc += 12;
  return sc;
}

/* ---------------- 主决策 ---------------- */
function decide(state) {
  var self = state.self;
  if (!self) return {};
  if (W === null) {
    W = buildWorld(state);
    lastPX = self.x;
    lastPY = self.y;
  }
  var tick = state.tick | 0;
  var enemies = state.enemies || [];
  var bullets = state.bullets || [];
  var items = state.items || [];
  var sx = self.x, sy = self.y;

  updateMem(enemies, tick);
  buildBulletPredictions(self, bullets);

  if (tick === 0) {
    var a0 = self.aim;
    if (enemies.length) a0 = Math.atan2(enemies[0].y - sy, enemies[0].x - sx);
    lastMove = 0; lastTurn = 0;
    lastPX = sx; lastPY = sy;
    return { move: 0, turn: 0, aim: a0, fire: false };
  }

  /* --- 威胁 --- */
  var bestD2 = 1e18, wx = 0, wy = 0;
  var i, f;
  for (i = 0; i < bCount; i++) {
    var off = bOff[i];
    for (f = 0; f < HF; f++) {
      var lim = 100 - f * 6;
      if (lim < 42) lim = 42;
      var dx = bPaths[off + f * 2] - sx;
      var dy = bPaths[off + f * 2 + 1] - sy;
      var dd = dx * dx + dy * dy;
      if (dd < lim * lim && dd < bestD2) {
        bestD2 = dd;
        wx = bPaths[off + f * 2];
        wy = bPaths[off + f * 2 + 1];
      }
    }
  }
  var danger = bestD2 < 1e17;

  /* --- 移动目标 --- */
  var goal = chooseGoal(self, enemies, items, tick);
  ensurePath(self, goal.x, goal.y, tick);
  var hasWp = nextWaypoint(self);

  var wantA = self.heading;
  if (danger) wantA = Math.atan2(sy - wy, sx - wx);
  else if (hasWp) wantA = Math.atan2(wpY - sy, wpX - sx);

  /* --- 卡墙检测 --- */
  var mdx = sx - lastPX, mdy = sy - lastPY;
  if (Math.abs(lastMove) > 0.6 && (mdx * mdx + mdy * mdy) < 0.25) stall++;
  else stall = 0;
  lastPX = sx; lastPY = sy;
  if (stall >= 7) {
    stall = 0;
    escapeUntil = tick + 12;
    escapeSign = ((tick >> 2) & 1) ? 1 : -1;
    pathArr = [];
    pathIdx = 0;
  }

  var speed = (self.power === 'boost' && (self.powerLeft | 0) > 0) ? 6 : 4;

  var bt = 0, bm = 0, bs = -1e18;
  if (tick < escapeUntil) {
    bt = escapeSign;
    bm = -0.85;
  } else {
    for (var ti = 0; ti < 5; ti++) {
      for (var mi = 0; mi < 3; mi++) {
        var sc = evalMove(self, TURNS[ti], MOVES[mi], wantA, speed);
        if (sc > bs) { bs = sc; bt = TURNS[ti]; bm = MOVES[mi]; }
      }
    }
  }

  /* --- 开火（用本帧结束时的预测位置，避免开炮瞬间炮口扎进墙里） --- */
  var ph = self.heading + bt * TURN_MAX;
  var px = sx + Math.cos(ph) * speed * bm;
  var py = sy + Math.sin(ph) * speed * bm;
  if (blockedAt(W, px, py)) { px = sx; py = sy; }

  var aimCmd = self.aim, fire = false;
  if (enemies.length) {
    var sh = pickShot(self, enemies, px, py);
    if (sh) { aimCmd = sh.angle; fire = sh.fire; }
  }

  lastTurn = bt;
  lastMove = bm;
  return { move: bm, turn: bt, aim: aimCmd, fire: fire };
}
