// @name DeepSeek Tank
'use strict';

// DeepSeek Tank - a self-contained bot for the 20 Hz top-down tank arena.
// No host APIs, timers, modules, or non-standard JavaScript are used.

const PI2 = Math.PI * 2;
const BODY_R = 16;
const TURN_STEP = 0.17;
const MAX_SPEED = 4;
const BOOST_SPEED = 6;
const BULLET_SPEED = 19;
const GRID = 20;
const NAV_CLEAR = 20;
const SIM_H = 15;
const NAV_SIM_H = 22;
const THREAT_NEAR = 165;
const DODGE_WINDOW = 8;
const APPROACH_DIST = 260;
const RETREAT_DIST = 105;
const JUKE_AFTER_COOLDOWN = 4;
const JUKE_ANGLE = 0.95;
const JUKE_RANGE = 520;
const JUKE_BACK_DIST = 230;
const MAX_FIRE_DIST = 850;
const COUNTER_DIST = 230;

// Per-match memory. The host reloads this file for every match.
let world = null;
let enemyMem = Object.create(null);
let targetId = -1;
let path = [];
let pathIndex = 0;
let pathGoalKey = '';
let nextPlanTick = 0;
let lastAimMode = true;
let jukeSide = 1;
let stuckFlip = 1;
let recoveryUntil = -1;
let recoveryTurn = 1;
let stuckRefX = 0;
let stuckRefY = 0;
let nextStuckCheck = 0;
let lastNavMove = 0;
let dodgeTurn = 0;
let counterSig = '';
let counterWait = 0;

function wrapAngle(a) {
  a = a % PI2;
  if (a > Math.PI) a -= PI2;
  else if (a <= -Math.PI) a += PI2;
  return a;
}

function clamp(v, lo, hi) {
  return v < lo ? lo : (v > hi ? hi : v);
}

function resetMatchMemory() {
  enemyMem = Object.create(null);
  targetId = -1;
  path = [];
  pathIndex = 0;
  pathGoalKey = '';
  nextPlanTick = 0;
  lastAimMode = true;
  jukeSide = 1;
  stuckFlip = 1;
  recoveryUntil = -1;
  recoveryTurn = 1;
  stuckRefX = 0;
  stuckRefY = 0;
  nextStuckCheck = 0;
  lastNavMove = 0;
  dodgeTurn = 0;
  counterSig = '';
  counterWait = 0;
}

function initWorld(state) {
  const w = state.width || 1200;
  const h = state.height || 720;
  const walls = state.walls || [];
  const gw = Math.ceil(w / GRID);
  const gh = Math.ceil(h / GRID);
  const n = gw * gh;
  const blocked = new Uint8Array(n);
  const half = GRID * 0.5;

  // Coarse occupancy grid inflated for the tank body. Whole rectangles are
  // marked, which is slightly conservative at corners but rasterizes quickly.
  for (let iy = 0; iy < gh; iy++) {
    const cy = iy * GRID + half;
    for (let ix = 0; ix < gw; ix++) {
      const cx = ix * GRID + half;
      if (cx < NAV_CLEAR || cx > w - NAV_CLEAR ||
          cy < NAV_CLEAR || cy > h - NAV_CLEAR) {
        blocked[iy * gw + ix] = 1;
      }
    }
  }

  for (let i = 0; i < walls.length; i++) {
    const q = walls[i];
    const ix0 = Math.max(0, Math.ceil((q[0] - NAV_CLEAR - half) / GRID));
    const ix1 = Math.min(gw - 1, Math.floor((q[0] + q[2] + NAV_CLEAR - half) / GRID));
    const iy0 = Math.max(0, Math.ceil((q[1] - NAV_CLEAR - half) / GRID));
    const iy1 = Math.min(gh - 1, Math.floor((q[1] + q[3] + NAV_CLEAR - half) / GRID));
    for (let iy = iy0; iy <= iy1; iy++) {
      const row = iy * gw;
      for (let ix = ix0; ix <= ix1; ix++) blocked[row + ix] = 1;
    }
  }

  world = {
    w: w,
    h: h,
    walls: walls,
    gw: gw,
    gh: gh,
    n: n,
    blocked: blocked,
    gScore: new Float32Array(n),
    gStamp: new Int32Array(n),
    closedStamp: new Int32Array(n),
    parent: new Int32Array(n),
    searchGen: 0
  };
}

function circleHitsList(x, y, r, walls) {
  const rr = r * r;
  for (let i = 0; i < walls.length; i++) {
    const q = walls[i];
    const wx = q[0], wy = q[1], wr = q[0] + q[2], wb = q[1] + q[3];
    let dx = 0, dy = 0;
    if (x < wx) dx = wx - x;
    else if (x > wr) dx = x - wr;
    if (y < wy) dy = wy - y;
    else if (y > wb) dy = y - wb;
    if (dx * dx + dy * dy < rr) return true;
  }
  return false;
}

function circleHitsWorld(x, y, r, w, walls) {
  if (x < r || x > w.w - r || y < r || y > w.h - r) return true;
  return circleHitsList(x, y, r, walls || w.walls);
}

function wallsNear(w, x, y, reach) {
  const out = [];
  const ws = w.walls;
  const x0 = x - reach, x1 = x + reach, y0 = y - reach, y1 = y + reach;
  for (let i = 0; i < ws.length; i++) {
    const q = ws[i];
    if (q[0] < x1 && q[0] + q[2] > x0 && q[1] < y1 && q[1] + q[3] > y0) out.push(q);
  }
  return out;
}

// Swept circle test, conservatively represented as a segment against
// radius-inflated wall rectangles. Also rejects boundary-clearance violations.
function segmentBlocked(w, x1, y1, x2, y2, r) {
  if (x1 < r || x1 > w.w - r || y1 < r || y1 > w.h - r ||
      x2 < r || x2 > w.w - r || y2 < r || y2 > w.h - r) return true;
  const dx = x2 - x1, dy = y2 - y1;
  const ws = w.walls;
  for (let i = 0; i < ws.length; i++) {
    const q = ws[i];
    const minx = q[0] - r, maxx = q[0] + q[2] + r;
    const miny = q[1] - r, maxy = q[1] + q[3] + r;
    let t0 = 0, t1 = 1;
    if (dx > -1e-10 && dx < 1e-10) {
      if (x1 < minx || x1 > maxx) continue;
    } else {
      let a = (minx - x1) / dx, b = (maxx - x1) / dx, t;
      if (a > b) { t = a; a = b; b = t; }
      if (a > t0) t0 = a;
      if (b < t1) t1 = b;
      if (t0 > t1) continue;
    }
    if (dy > -1e-10 && dy < 1e-10) {
      if (y1 < miny || y1 > maxy) continue;
    } else {
      let a = (miny - y1) / dy, b = (maxy - y1) / dy, t;
      if (a > b) { t = a; a = b; b = t; }
      if (a > t0) t0 = a;
      if (b < t1) t1 = b;
      if (t0 > t1) continue;
    }
    if (t0 <= 1 && t1 >= 0) return true;
  }
  return false;
}

function lineOfSight(w, x1, y1, x2, y2, bulletRadius) {
  return !segmentBlocked(w, x1, y1, x2, y2, bulletRadius);
}

function nearestFreeCell(w, x, y, maxR) {
  const gw = w.gw, gh = w.gh, blocked = w.blocked, half = GRID * 0.5;
  const cx = Math.floor(x / GRID), cy = Math.floor(y / GRID);
  let best = -1, bestD = 1e30;
  const x0 = Math.max(0, cx - maxR), x1 = Math.min(gw - 1, cx + maxR);
  const y0 = Math.max(0, cy - maxR), y1 = Math.min(gh - 1, cy + maxR);
  for (let iy = y0; iy <= y1; iy++) {
    const row = iy * gw;
    const py = iy * GRID + half;
    for (let ix = x0; ix <= x1; ix++) {
      const id = row + ix;
      if (blocked[id]) continue;
      const px = ix * GRID + half;
      const d = (px - x) * (px - x) + (py - y) * (py - y);
      if (d < bestD) { bestD = d; best = id; }
    }
  }
  return best;
}

function octile(ax, ay, bx, by) {
  const dx = Math.abs(ax - bx), dy = Math.abs(ay - by);
  return (dx + dy) - 0.5857864376 * (dx < dy ? dx : dy);
}

function astar(w, start, goal) {
  const n = w.n, gw = w.gw, gh = w.gh, blocked = w.blocked;
  const g = w.gScore, gs = w.gStamp, cs = w.closedStamp, parent = w.parent;
  const gen = ++w.searchGen;
  const sxi = start % gw, syi = (start / gw) | 0;
  const gxi = goal % gw, gyi = (goal / gw) | 0;

  // Binary min-heap, stored in two parallel arrays.
  const heapId = [start];
  const heapF = [octile(sxi, syi, gxi, gyi)];
  gs[start] = gen;
  g[start] = 0;
  parent[start] = -1;
  let expanded = 0;
  const MAX_EXPANSIONS = 1750;

  function heapPush(id, f) {
    let i = heapId.length;
    heapId.push(id);
    heapF.push(f);
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heapF[p] <= f) break;
      heapId[i] = heapId[p];
      heapF[i] = heapF[p];
      i = p;
    }
    heapId[i] = id;
    heapF[i] = f;
  }

  function heapPop() {
    const out = heapId[0];
    const lastId = heapId.pop();
    const lastF = heapF.pop();
    const len = heapId.length;
    if (len > 0) {
      let i = 0;
      while (true) {
        let c = i * 2 + 1;
        if (c >= len) break;
        if (c + 1 < len && heapF[c + 1] < heapF[c]) c++;
        if (heapF[c] >= lastF) break;
        heapId[i] = heapId[c];
        heapF[i] = heapF[c];
        i = c;
      }
      heapId[i] = lastId;
      heapF[i] = lastF;
    }
    return out;
  }

  while (heapId.length > 0) {
    const id = heapPop();
    if (cs[id] === gen) continue;
    cs[id] = gen;
    if (id === goal) {
      const pts = [];
      let cur = goal;
      let guard = 0;
      while (cur !== -1 && guard++ < n + 1) {
        pts.push([
          (cur % gw) * GRID + GRID * 0.5,
          ((cur / gw) | 0) * GRID + GRID * 0.5
        ]);
        if (cur === start) break;
        cur = parent[cur];
      }
      pts.reverse();
      return pts;
    }
    if (++expanded > MAX_EXPANSIONS) break;

    const x = id % gw, y = (id / gw) | 0;
    const baseG = g[id];
    for (let oy = -1; oy <= 1; oy++) {
      const ny = y + oy;
      if (ny < 0 || ny >= gh) continue;
      for (let ox = -1; ox <= 1; ox++) {
        if (ox === 0 && oy === 0) continue;
        const nx = x + ox;
        if (nx < 0 || nx >= gw) continue;
        const nid = ny * gw + nx;
        if (blocked[nid]) continue;
        if (ox !== 0 && oy !== 0) {
          // Do not cut across a blocked cell corner.
          if (blocked[y * gw + nx] || blocked[ny * gw + x]) continue;
        }
        const step = (ox !== 0 && oy !== 0) ? 1.4142135624 : 1;
        const ng = baseG + step;
        if (gs[nid] !== gen || ng < g[nid]) {
          gs[nid] = gen;
          g[nid] = ng;
          parent[nid] = id;
          heapPush(nid, ng + octile(nx, ny, gxi, gyi));
        }
      }
    }
  }
  return null;
}

function planPath(w, self, gx, gy) {
  const start = nearestFreeCell(w, self.x, self.y, 3);
  const goal = nearestFreeCell(w, gx, gy, 3);
  if (start < 0 || goal < 0) return null;
  const cells = astar(w, start, goal);
  if (!cells || cells.length === 0) return null;

  // Greedy string-pulling using a conservative body clearance.
  const out = [];
  const clearR = 18.2;
  let curX = self.x, curY = self.y;
  let i = 0;
  while (i < cells.length) {
    let far = i;
    const maxJ = Math.min(cells.length - 1, i + 36);
    for (let j = maxJ; j > i; j--) {
      const p = cells[j];
      if (!segmentBlocked(w, curX, curY, p[0], p[1], clearR)) {
        far = j;
        break;
      }
    }
    out.push(cells[far]);
    curX = cells[far][0];
    curY = cells[far][1];
    i = far + 1;
  }

  const last = out[out.length - 1];
  if (last && (last[0] !== gx || last[1] !== gy) &&
      !segmentBlocked(w, last[0], last[1], gx, gy, 17)) {
    out.push([gx, gy]);
  }
  return out;
}

function updateEnemyMem(e, tick) {
  const old = enemyMem[e.id];
  if (!old || old.tick !== tick - 1) {
    enemyMem[e.id] = { x: e.x, y: e.y, tick: tick, vx: 0, vy: 0 };
    return enemyMem[e.id];
  }
  let ix = e.x - old.x, iy = e.y - old.y;
  if (ix * ix + iy * iy > 49) {
    old.vx = 0;
    old.vy = 0;
  } else {
    old.vx = old.vx * 0.35 + ix * 0.65;
    old.vy = old.vy * 0.35 + iy * 0.65;
    const sp = Math.sqrt(old.vx * old.vx + old.vy * old.vy);
    if (sp > 6.05) {
      old.vx *= 6.05 / sp;
      old.vy *= 6.05 / sp;
    }
  }
  old.x = e.x;
  old.y = e.y;
  old.tick = tick;
  return old;
}

function chooseTarget(self, enemies, w, tick, br) {
  let bestVisible = null, bestVisibleScore = 1e30;
  let bestHidden = null, bestHiddenScore = 1e30;
  for (let i = 0; i < enemies.length; i++) {
    const e = enemies[i];
    const dx = e.x - self.x, dy = e.y - self.y;
    const d = Math.sqrt(dx * dx + dy * dy);
    const off = Math.abs(wrapAngle(Math.atan2(dy, dx) - self.heading));
    const visible = lineOfSight(w, self.x, self.y, e.x, e.y, br);
    if (visible) {
      let score = d + off * 45;
      if (e.id === targetId) score -= 55;
      if (e.power === 'shield') score += 35;
      if (score < bestVisibleScore) {
        bestVisibleScore = score;
        bestVisible = e;
      }
    } else {
      let score = d;
      if (e.id === targetId) score -= 30;
      if (score < bestHiddenScore) {
        bestHiddenScore = score;
        bestHidden = e;
      }
    }
  }
  return bestVisible || bestHidden;
}

function solveAimFrom(sx, sy, e, mem, w, br) {
  let vx = mem ? mem.vx : 0;
  let vy = mem ? mem.vy : 0;
  let px = e.x, py = e.y;
  let t = Math.sqrt((e.x - sx) * (e.x - sx) +
                    (e.y - sy) * (e.y - sy)) / BULLET_SPEED;
  if (t > 60) t = 60;
  for (let k = 0; k < 3; k++) {
    px = clamp(e.x + vx * t, BODY_R + 1.5, w.w - BODY_R - 1.5);
    py = clamp(e.y + vy * t, BODY_R + 1.5, w.h - BODY_R - 1.5);
    const dx = px - sx, dy = py - sy;
    t = Math.sqrt(dx * dx + dy * dy) / BULLET_SPEED;
    if (t > 60) t = 60;
  }
  const dx = px - sx, dy = py - sy;
  return {
    x: px,
    y: py,
    t: t,
    ang: Math.atan2(dy, dx),
    clear: lineOfSight(w, sx, sy, px, py, br)
  };
}

function solveAim(self, e, mem, w, br) {
  return solveAimFrom(self.x, self.y, e, mem, w, br);
}

function shotAligned(sx, sy, heading, e, mem, w, br) {
  const sol = solveAimFrom(sx, sy, e, mem, w, br);
  let ang, dist, flight;
  if (sol.clear) {
    ang = sol.ang;
    dist = Math.sqrt((sol.x - sx) * (sol.x - sx) + (sol.y - sy) * (sol.y - sy));
    flight = sol.t;
  } else if (lineOfSight(w, sx, sy, e.x, e.y, br)) {
    const dx = e.x - sx, dy = e.y - sy;
    ang = Math.atan2(dy, dx);
    dist = Math.sqrt(dx * dx + dy * dy);
    flight = dist / BULLET_SPEED;
  } else {
    return false;
  }
  if (dist < 0.5 || dist > MAX_FIRE_DIST || flight > 65) return false;
  const diff = Math.abs(wrapAngle(ang - heading));
  return diff <= Math.atan2(13 + br, Math.max(16, dist));
}

// Predict one nearby bullet for SIM_H frames, including wall bounces. Bullet
// motion is integrated in continuous fractions of each frame.
function predictThreat(bx, by, bvx, bvy, rad, steps, self, w) {
  const ws = w.walls;
  let x = bx, y = by, vx = bvx, vy = bvy;
  const px = [], py = [];
  px[0] = bx;
  py[0] = by;
  let near = false;
  for (let t = 1; t <= steps; t++) {
    let rem = 1, guard = 0;
    while (rem > 1e-7 && guard < 5) {
      guard++;
      const dx = vx * rem, dy = vy * rem;
      let tbest = 1, axis = 0;

      if (dx > 0) {
        const tt = (w.w - rad - x) / dx;
        if (tt >= -1e-9 && tt < tbest) { tbest = tt; axis = 1; }
      } else if (dx < 0) {
        const tt = (rad - x) / dx;
        if (tt >= -1e-9 && tt < tbest) { tbest = tt; axis = 1; }
      }
      if (dy > 0) {
        const tt = (w.h - rad - y) / dy;
        if (tt >= -1e-9 && tt < tbest) { tbest = tt; axis = 2; }
      } else if (dy < 0) {
        const tt = (rad - y) / dy;
        if (tt >= -1e-9 && tt < tbest) { tbest = tt; axis = 2; }
      }

      for (let wi = 0; wi < ws.length; wi++) {
        const q = ws[wi];
        const minx = q[0] - rad, maxx = q[0] + q[2] + rad;
        const miny = q[1] - rad, maxy = q[1] + q[3] + rad;
        let tmin = 0, tmax = 1, ax = 0;
        if (dx > -1e-10 && dx < 1e-10) {
          if (x <= minx || x >= maxx) continue;
        } else {
          let a = (minx - x) / dx, c = (maxx - x) / dx, tmp;
          if (a > c) { tmp = a; a = c; c = tmp; }
          if (a > tmin) { tmin = a; ax = 1; }
          if (c < tmax) tmax = c;
          if (tmin > tmax) continue;
        }
        if (dy > -1e-10 && dy < 1e-10) {
          if (y <= miny || y >= maxy) continue;
        } else {
          let a = (miny - y) / dy, c = (maxy - y) / dy, tmp;
          if (a > c) { tmp = a; a = c; c = tmp; }
          if (a > tmin) { tmin = a; ax = 2; }
          if (c < tmax) tmax = c;
          if (tmin > tmax) continue;
        }
        if (tmin > 1e-7 && tmin < 1 && tmin < tbest) {
          tbest = tmin;
          axis = ax;
        }
      }

      if (tbest < 1 - 1e-7) {
        if (tbest < 0) tbest = 0;
        x += dx * tbest;
        y += dy * tbest;
        if (axis & 1) vx = -vx;
        if (axis & 2) vy = -vy;
        rem *= (1 - tbest);
        if (tbest <= 1e-7) break;
      } else {
        x += dx;
        y += dy;
        rem = 0;
      }
    }
    px[t] = x;
    py[t] = y;
    const qx = x - self.x, qy = y - self.y;
    if (qx * qx + qy * qy < THREAT_NEAR * THREAT_NEAR) near = true;
  }
  if (!near) return null;
  return { px: px, py: py, rad: rad, steps: steps };
}

function buildThreats(state, self, w, H) {
  const out = [];
  const bs = state.bullets;
  if (!bs || bs.length === 0) return out;
  const far = (BULLET_SPEED + BOOST_SPEED) * H + 55;
  const far2 = far * far;
  for (let bi = 0; bi < bs.length; bi++) {
    const b = bs[bi];
    if (b.owner === self.id && !b.bounced) continue;
    const ox = b.x - self.x, oy = b.y - self.y;
    if (ox * ox + oy * oy > far2) continue;
    const rad = b.radius || 0;
    let steps = H;
    if (b.life < steps) steps = b.life | 0;
    if (steps <= 0) continue;
    const th = predictThreat(b.x, b.y, b.vx, b.vy, rad, steps, self, w);
    if (th) out.push(th);
  }
  return out;
}

// Roll out one immediate control choice under the same broad heading policy
// used by the controller: steer toward the tactical heading, except that a
// turn away from it is treated as a committed evasive arc for five frames.
// A collision with a wall/tank stops translation for the test.
function rollout(turn, move, self, enemies, threats, w, localWalls, maxSpeed, H, followHeading) {
  const rr = BODY_R + 0.3;
  let x = self.x, y = self.y, h = self.heading;
  let hitT = H + 1, wallT = H + 1, tankT = H + 1;
  let minMargin = 1000, blocked = false;
  let evadeLeft = 0;

  for (let t = 1; t <= H; t++) {
    const ox = x, oy = y;
    let appliedTurn;
    if (t === 1) appliedTurn = turn;
    else if (evadeLeft > 0) {
      appliedTurn = turn;
      evadeLeft--;
    } else {
      appliedTurn = clamp(wrapAngle(followHeading - h) / TURN_STEP, -1, 1);
    }
    h = wrapAngle(h + appliedTurn * TURN_STEP);
    if (t === 1 && turn !== 0 &&
        wrapAngle(followHeading - h) * turn < -0.02) {
      evadeLeft = 4;
    }
    if (!blocked && move !== 0) {
      const nx = x + Math.cos(h) * move * maxSpeed;
      const ny = y + Math.sin(h) * move * maxSpeed;
      let collided = false;
      if (nx < rr || nx > w.w - rr || ny < rr || ny > w.h - rr ||
          circleHitsList(nx, ny, rr, localWalls)) {
        collided = true;
        if (wallT > H) wallT = t;
      } else {
        for (let ei = 0; ei < enemies.length; ei++) {
          const e = enemies[ei];
          const ex = nx - e.x, ey = ny - e.y;
          if (ex * ex + ey * ey < 31.2 * 31.2) {
            collided = true;
            if (tankT > H) tankT = t;
            break;
          }
        }
      }
      if (collided) blocked = true;
      else { x = nx; y = ny; }
    }

    for (let k = 0; k < threats.length; k++) {
      const th = threats[k];
      if (t > th.steps) continue;
      // Relative swept motion over this frame. Checking the full segment avoids
      // both tunnelling and the artificial preference for a closer late miss.
      const rx0 = ox - th.px[t - 1], ry0 = oy - th.py[t - 1];
      const rdx = (x - th.px[t]) - rx0;
      const rdy = (y - th.py[t]) - ry0;
      let s = 0;
      const r2 = rdx * rdx + rdy * rdy;
      if (r2 > 1e-10) {
        s = -(rx0 * rdx + ry0 * rdy) / r2;
        if (s < 0) s = 0;
        else if (s > 1) s = 1;
      }
      const dx = rx0 + rdx * s, dy = ry0 + rdy * s;
      const margin = Math.sqrt(dx * dx + dy * dy) - (BODY_R + th.rad);
      if (margin < minMargin) minMargin = margin;
      if (margin < 0.05 && hitT > H) hitT = t;
    }
  }
  return { hitT: hitT, wallT: wallT, tankT: tankT, minMargin: minMargin };
}

function safetyCost(r, H) {
  let c = 0;
  const lethalH = H < DODGE_WINDOW ? H : DODGE_WINDOW;
  if (r.hitT <= lethalH) {
    c += 10000000 - r.hitT * 100000 - Math.min(r.minMargin, 4) * 300;
  } else {
    c -= Math.min(Math.max(r.minMargin, -10), 16) * 0.4;
  }
  if (r.wallT <= H) c += 5000 - r.wallT * 150;
  if (r.tankT <= H) c += 1800 - r.tankT * 40;
  return c;
}

function chooseItemGoal(self, target, state, w, br) {
  if (state.mode !== 'items' || !state.items || !state.items.length) return null;
  if (hasFreshPower(self)) return null;
  const td = Math.sqrt((target.x - self.x) * (target.x - self.x) +
                       (target.y - self.y) * (target.y - self.y));
  let best = null, bestVal = 1e30;
  for (let i = 0; i < state.items.length; i++) {
    const it = state.items[i];
    const dx = it.x - self.x, dy = it.y - self.y;
    const d = Math.sqrt(dx * dx + dy * dy);
    if (d > 430) continue;
    let mult = 1.0;
    if (it.type === 'shield') mult = 0.72;
    else if (it.type === 'rapid') mult = 0.83;
    else if (it.type === 'big') mult = 0.88;
    else if (it.type === 'boost') mult = 0.92;
    const val = d * mult;
    if (val < td * 1.5 + 45 && val < bestVal) {
      bestVal = val;
      best = it;
    }
  }
  return best;
}

function hasFreshPower(self) {
  if (!self.power) return false;
  const left = self.powerLeft | 0;
  if (self.power === 'spread' || self.power === 'big') return left > 0;
  return left > 24;
}

// Briefly break off a visible fight to collect a nearby power-up. This is only
// done at short range, while the opponent is reloading (or when the pickup is
// almost underneath us), and the safety planner still has veto power.
function chooseCombatItem(self, target, state, w) {
  if (state.mode !== 'items' || !state.items || !state.items.length) return null;
  if (hasFreshPower(self)) return null;
  const td = Math.sqrt((target.x - self.x) * (target.x - self.x) +
                       (target.y - self.y) * (target.y - self.y));
  const targetReloading = (target.cooldown | 0) > 0;
  let best = null, bestD = 1e30;
  for (let i = 0; i < state.items.length; i++) {
    const it = state.items[i];
    const dx = it.x - self.x, dy = it.y - self.y;
    const d = Math.sqrt(dx * dx + dy * dy);
    let limit = 95;
    if (it.type === 'shield') limit = 125;
    else if (it.type === 'rapid') limit = 110;
    else if (it.type === 'boost') limit = 105;
    else if (it.type === 'big') limit = 85;
    else if (it.type === 'spread') limit = 80;
    if (d > limit) continue;
    if (!lineOfSight(w, self.x, self.y, it.x, it.y, 0)) continue;
    const defensive = it.type === 'shield' || it.type === 'rapid' || it.type === 'boost';
    const canReachWhileReloading = targetReloading && td > 130 &&
      d <= (target.cooldown | 0) * MAX_SPEED + 20;
    const nearUnderfoot = defensive && d < 48 && td > 120;
    if (!canReachWhileReloading && !nearUnderfoot) continue;
    if (d < bestD) { bestD = d; best = it; }
  }
  return best;
}

function decide(state) {
  const self = state.self;
  const enemies = state.enemies || [];
  const tick = state.tick | 0;

  if (!world || world.w !== (state.width || 1200) ||
      world.h !== (state.height || 720) || tick === 0) {
    initWorld(state);
    resetMatchMemory();
  }
  const w = world;
  if (!self) return { move: 0, turn: 0, fire: false };

  for (let i = 0; i < enemies.length; i++) updateEnemyMem(enemies[i], tick);

  if (enemies.length === 0) {
    return { move: 0, turn: 0, fire: false };
  }

  const br = (self.power === 'big') ? 10 : 0;
  const maxSpeed = (self.power === 'boost') ? BOOST_SPEED : MAX_SPEED;

  const target = chooseTarget(self, enemies, w, tick, br);
  if (!target) return { move: 0, turn: 0, fire: false };
  targetId = target.id;
  const targetDist = Math.sqrt((target.x - self.x) * (target.x - self.x) +
                               (target.y - self.y) * (target.y - self.y));
  const targetVisible = lineOfSight(w, self.x, self.y, target.x, target.y, br);
  let aimMode = targetVisible;
  let detourItem = null;
  if (aimMode) {
    detourItem = chooseCombatItem(self, target, state, w);
    if (detourItem) aimMode = false;
  }
  const H = aimMode ? SIM_H : NAV_SIM_H;
  const localWalls = wallsNear(w, self.x, self.y, maxSpeed * H + 70);
  const threats = buildThreats(state, self, w, H);

  const cooldown = self.cooldown | 0;
  let counterThreats = null;
  let counterIds = '';
  let counterOppId = null;
  let counterNearest = 1e30;
  for (let i = 0; i < enemies.length; i++) {
    const e = enemies[i];
    if ((e.cooldown | 0) > 0) continue;
    const dx = self.x - e.x, dy = self.y - e.y;
    const ed = Math.sqrt(dx * dx + dy * dy);
    if (ed < 1 || ed > COUNTER_DIST) continue;
    const er = (e.power === 'big') ? 10 : 0;
    if (!lineOfSight(w, e.x, e.y, self.x, self.y, er)) continue;
    const toAng = Math.atan2(dy, dx);
    if (Math.abs(wrapAngle(toAng - e.heading)) >
        TURN_STEP + Math.atan2(BODY_R + er + 1, ed)) continue;
    // Assume the shooter also advances a full frame along its heading before
    // the shot (the common case for an aligned attacker).
    const mx = e.x + Math.cos(e.heading) * MAX_SPEED + Math.cos(toAng) * BULLET_SPEED;
    const my = e.y + Math.sin(e.heading) * MAX_SPEED + Math.sin(toAng) * BULLET_SPEED;
    const th = predictThreat(mx, my, Math.cos(toAng) * BULLET_SPEED,
                             Math.sin(toAng) * BULLET_SPEED, er, H, self, w);
    if (th) {
      if (!counterThreats) counterThreats = [];
      counterThreats.push(th);
      counterIds += e.id + ',';
      if (ed < counterNearest) { counterNearest = ed; counterOppId = e.id; }
    }
  }
  let allThreats = threats;
  let useCounter = false;
  if (counterThreats) {
    const patience = (counterOppId !== null &&
                      String(self.id) < String(counterOppId)) ? 2 : 4;
    if (cooldown > 0) {
      useCounter = true;
      counterSig = counterIds;
      counterWait = 0;
    } else {
      if (counterSig !== counterIds) {
        counterSig = counterIds;
        counterWait = 0;
      }
      useCounter = counterWait < patience;
    }
    if (useCounter) allThreats = threats.concat(counterThreats);
  } else {
    counterSig = '';
    counterWait = 0;
  }
  let aimAng = 0, sol = null, juking = false;
  let desiredHeading = 0, desiredTurnTarget = 0, preMove = 0;
  let followHeading = 0;
  let recovery = false;
  let navKind = 'enemy';
  let goalX = target.x, goalY = target.y;
  let navKey = '';

  if (!aimMode) {
    const item = detourItem || chooseItemGoal(self, target, state, w, br);
    if (item) {
      navKind = 'item';
      goalX = item.x;
      goalY = item.y;
      navKey = 'i' + Math.round(goalX / 8) + ':' + Math.round(goalY / 8);
    } else {
      navKey = 'e' + target.id;
    }

    if (lastAimMode) {
      stuckRefX = self.x;
      stuckRefY = self.y;
      nextStuckCheck = tick + 9;
      lastNavMove = 0;
      recoveryUntil = -1;
    }
    recovery = tick < recoveryUntil;

    if (!recovery && tick >= nextStuckCheck) {
      if (lastNavMove > 0.4) {
        const dx = self.x - stuckRefX, dy = self.y - stuckRefY;
        if (dx * dx + dy * dy < 25) {
          recoveryUntil = tick + 11;
          recoveryTurn = stuckFlip;
          stuckFlip = -stuckFlip;
          recovery = true;
          nextPlanTick = recoveryUntil;
          path = [];
          pathIndex = 0;
        }
      }
      stuckRefX = self.x;
      stuckRefY = self.y;
      nextStuckCheck = tick + 9;
    }

    if (recovery) {
      desiredTurnTarget = recoveryTurn;
      followHeading = wrapAngle(self.heading + recoveryTurn * TURN_STEP * 5);
      preMove = -1;
    } else {
      let planGoalX = goalX, planGoalY = goalY;
      let key = navKey;
      if (tick >= nextPlanTick || !path || path.length === 0 ||
          pathIndex >= path.length || pathGoalKey !== key) {
        let p = planPath(w, self, planGoalX, planGoalY);
        if (!p && navKind === 'item') {
          navKind = 'enemy';
          navKey = 'e' + target.id;
          planGoalX = target.x;
          planGoalY = target.y;
          key = navKey;
          p = planPath(w, self, planGoalX, planGoalY);
        }
        path = p || [];
        pathIndex = 0;
        pathGoalKey = key;
        nextPlanTick = tick + (path.length ? 10 : 3);
      }

      const lastWp = path.length - 1;
      const acceptR = maxSpeed > MAX_SPEED ? 9 : 5;
      while (pathIndex < lastWp) {
        const wp = path[pathIndex];
        const dx = self.x - wp[0], dy = self.y - wp[1];
        // Use a tight acceptance radius. Cutting a maze corner at 16 px would
        // leave the 72 px corridor and make the next waypoint unreachable.
        if (dx * dx + dy * dy < acceptR * acceptR) pathIndex++;
        else break;
      }
      let tx = planGoalX, ty = planGoalY;
      if (path.length > 0) {
        const wp = path[Math.min(pathIndex, lastWp)];
        tx = wp[0];
        ty = wp[1];
      }
      desiredHeading = Math.atan2(ty - self.y, tx - self.x);
      desiredTurnTarget = desiredHeading;
      followHeading = desiredHeading;
      preMove = 1;
    }
  } else {
    sol = solveAim(self, target, enemyMem[target.id], w, br);
    const directAng = Math.atan2(target.y - self.y, target.x - self.x);
    aimAng = sol.clear ? sol.ang : directAng;
    preMove = targetDist > APPROACH_DIST ? 1 : (targetDist < RETREAT_DIST ? -1 : 0);

    if (cooldown > JUKE_AFTER_COOLDOWN && targetDist > 55 && targetDist < JUKE_RANGE) {
      const off = JUKE_ANGLE;
      let jh = aimAng + jukeSide * off;
      let jx = self.x + Math.cos(jh) * 34;
      let jy = self.y + Math.sin(jh) * 34;
      if (circleHitsWorld(jx, jy, 17, w, localWalls)) {
        jh = aimAng - jukeSide * off;
        jx = self.x + Math.cos(jh) * 34;
        jy = self.y + Math.sin(jh) * 34;
        if (!circleHitsWorld(jx, jy, 17, w, localWalls)) jukeSide = -jukeSide;
        else jh = aimAng;
      }
      if (jh !== aimAng) {
        juking = true;
        desiredHeading = jh;
        // After a shot, give ground while twisting away instead of walking
        // into a close-range mutual-kill exchange.
        if (targetDist < JUKE_BACK_DIST) preMove = -1;
        else if (preMove === 0) preMove = 1;
      } else {
        desiredHeading = aimAng;
      }
    } else {
      desiredHeading = aimAng;
    }
    desiredTurnTarget = desiredHeading;
    followHeading = desiredHeading;
    path = [];
    pathIndex = 0;
    lastNavMove = 0;
    if (!lastAimMode) nextStuckCheck = tick + 9;
  }

  // Candidate turns: a coarse fan plus the exact turn toward the tactical
  // heading. Moves include partial speeds because the game accepts them.
  const baseTurns = [-1, -0.6666666667, -0.3333333333, 0, 0.3333333333, 0.6666666667, 1];
  const baseMoves = [-1, -0.5, 0, 0.5, 1];
  let exactTurn;
  if (recovery) exactTurn = recoveryTurn;
  else exactTurn = clamp(wrapAngle(desiredTurnTarget - self.heading) / TURN_STEP, -1, 1);
  const turns = baseTurns.slice();
  turns.push(exactTurn);
  const moves = baseMoves.slice();
  let moveFound = false;
  for (let i = 0; i < moves.length; i++) if (Math.abs(moves[i] - preMove) < 1e-7) moveFound = true;
  if (!moveFound) moves.push(preMove);

  // Is a peek from cover possible right now? If so, prefer turning the hull
  // toward the target while hidden, then stepping out with a shot ready.
  // The opponent sees the pre-move state and cannot react until next frame.
  let peekAimAng = 0, peekReachable = false;
  if (!aimMode && cooldown <= 0 && (target.cooldown | 0) <= 0 && targetDist < 420) {
    peekAimAng = Math.atan2(target.y - self.y, target.x - self.x);
    outer:
    for (let ti = 0; ti < turns.length; ti++) {
      const tt = clamp(turns[ti], -1, 1);
      const hh = wrapAngle(self.heading + tt * TURN_STEP);
      const cc = Math.cos(hh), ss = Math.sin(hh);
      for (let mi = 0; mi < moves.length; mi++) {
        const mm = clamp(moves[mi], -1, 1);
        if (mm === 0) continue;
        const xx = self.x + cc * mm * maxSpeed;
        const yy = self.y + ss * mm * maxSpeed;
        if (circleHitsWorld(xx, yy, BODY_R + 0.3, w, localWalls)) continue;
        if (lineOfSight(w, xx, yy, target.x, target.y, br)) {
          peekReachable = true;
          break outer;
        }
      }
    }
  }

  function chooseAgainst(threatList) {
    let bt = 0, bm = 0, bestScore = -1e300, bht = H + 1;
    let anySafe = false;
    for (let ti = 0; ti < turns.length; ti++) {
      const turn = clamp(turns[ti], -1, 1);
      for (let mi = 0; mi < moves.length; mi++) {
        const move = clamp(moves[mi], -1, 1);
        const res = rollout(turn, move, self, enemies, threatList, w,
                            localWalls, maxSpeed, H, followHeading);
        if (res.hitT > DODGE_WINDOW) anySafe = true;
        const h1 = wrapAngle(self.heading + turn * TURN_STEP);
        let peekExposed = false, peekFire = false;
        if (!aimMode && cooldown <= 0) {
          let px = self.x, py = self.y;
          if (move !== 0) {
            const qx = self.x + Math.cos(h1) * move * maxSpeed;
            const qy = self.y + Math.sin(h1) * move * maxSpeed;
            if (!circleHitsWorld(qx, qy, BODY_R + 0.3, w, localWalls)) {
              px = qx; py = qy;
            }
          }
          peekExposed = lineOfSight(w, px, py, target.x, target.y, br);
          if (peekExposed) {
            peekFire = shotAligned(px, py, h1, target, enemyMem[target.id], w, br);
          }
        }
        let tac;
        if (recovery) {
          tac = -Math.abs(turn - recoveryTurn) * 110 - Math.abs(move + 1) * 24;
        } else if (aimMode) {
          const e = Math.abs(wrapAngle(desiredHeading - h1));
          if (juking) {
            // Keeping the hull moving matters more than the sign of that motion
            // while twisting off the firing line. Prefer forward, but reverse is
            // much better than freezing when a forward arc intersects a bullet.
            tac = -e * 130 - Math.abs(move - preMove) * 8 + Math.abs(move) * 16;
          } else {
            tac = -e * 130 - Math.abs(move - preMove) * 24;
          }
          if (cooldown <= 1 && sol && sol.clear) {
            const sd = Math.sqrt((sol.x - self.x) * (sol.x - self.x) +
                                 (sol.y - self.y) * (sol.y - self.y));
            const diff = Math.abs(wrapAngle(sol.ang - h1));
            if (diff <= Math.atan2(13 + br, Math.max(16, sd))) tac += 40;
          }
        } else {
          const err = wrapAngle(desiredHeading - h1);
          const travelAng = move < 0 ? wrapAngle(h1 + Math.PI) : h1;
          const errTravel = wrapAngle(desiredHeading - travelAng);
          tac = move * maxSpeed * Math.cos(err) * 8
              - Math.abs(errTravel) * 2.4
              - Math.abs(move) * 0.5
              + (move >= 0 ? 0.15 : -0.15);
          if (!aimMode && cooldown <= 0) {
            if (peekFire) {
              tac += 200000;
            } else if (peekReachable && (target.cooldown | 0) <= 0 && peekExposed) {
              tac -= 50000;
            }
            if (peekReachable && (target.cooldown | 0) <= 0 && !peekExposed) {
              const ae = Math.abs(wrapAngle(peekAimAng - h1));
              tac += 160 - ae * 150;
              if (move === 0) tac += 20;
            }
          }
        }
        let score = tac - safetyCost(res, H);
        if (res.hitT <= DODGE_WINDOW && dodgeTurn !== 0 && turn * dodgeTurn > 0) score += 25;
        if (score > bestScore) {
          bestScore = score;
          bt = turn;
          bm = move;
          bht = res.hitT;
        }
      }
    }
    return { turn: bt, move: bm, hitT: bht, anySafe: anySafe };
  }

  const actualBest = chooseAgainst(threats);
  let picked = actualBest;
  if (useCounter) {
    const counterBest = chooseAgainst(allThreats);
    // Yield only if there is a genuinely survivable alternative. If even the
    // virtual counter-shot cannot be dodged, ignore it and use the normal plan
    // (usually aiming/firing first is then the only winning chance).
    if (counterBest.anySafe) picked = counterBest;
  }
  let bestTurn = picked.turn, bestMove = picked.move, bestHitT = picked.hitT;

  // A tiny deadband prevents serializing useless -0 / near-zero noise.
  if (Math.abs(bestTurn) < 1e-6) bestTurn = 0;
  if (Math.abs(bestMove) < 1e-6) bestMove = 0;

  // Any enemy may be engaged, not just the chase target.
  let fire = false;
  const newHeading = wrapAngle(self.heading + bestTurn * TURN_STEP);
  if (cooldown <= 0 && enemies.length > 0) {
    let fx = self.x, fy = self.y;
    if (bestMove !== 0) {
      const qx = self.x + Math.cos(newHeading) * bestMove * maxSpeed;
      const qy = self.y + Math.sin(newHeading) * bestMove * maxSpeed;
      if (!circleHitsWorld(qx, qy, BODY_R + 0.3, w, localWalls)) {
        fx = qx; fy = qy;
      }
    }
    for (let i = 0; i < enemies.length; i++) {
      const e = enemies[i];
      const mem = enemyMem[e.id];
      if (shotAligned(self.x, self.y, newHeading, e, mem, w, br) ||
          (bestMove !== 0 && shotAligned(fx, fy, newHeading, e, mem, w, br))) {
        fire = true;
        break;
      }
    }
  }

  if (fire) jukeSide = -jukeSide;
  if (counterThreats) {
    if (fire) counterWait = 0;
    else if (cooldown <= 0) counterWait++;
  } else {
    counterWait = 0;
    counterSig = '';
  }

  lastNavMove = bestMove;
  lastAimMode = aimMode;
  if (bestHitT <= DODGE_WINDOW) {
    if (Math.abs(bestTurn) > 0.2) dodgeTurn = bestTurn > 0 ? 1 : -1;
  } else {
    dodgeTurn = 0;
  }

  return { move: bestMove, turn: bestTurn, fire: fire };
}