// @name 绕墙猎手
const W = 1200, H = 720, CELL = 40;
const COLS = 30, ROWS = 18, N = COLS * ROWS;
const TANK_R = 16, PATH_R = 20;
const BULLET_SPEED = 19;

let lastTick = -1;
let path = [];
let pathIndex = 0;
let nextPlan = 0;
let blocked = null;
let prev = {};
let stuck = 0;
let lastX = 0, lastY = 0;
let reverseUntil = 0;
let strafeSign = 1;

function clamp(v, a, b) { return v < a ? a : (v > b ? b : v); }
function wrap(a) { return Math.atan2(Math.sin(a), Math.cos(a)); }
function dist(ax, ay, bx, by) { return Math.hypot(ax - bx, ay - by); }

function pointInRect(x, y, w) {
  return x >= w[0] && x <= w[0] + w[2] && y >= w[1] && y <= w[1] + w[3];
}

function circleHitsRect(x, y, r, w) {
  const cx = clamp(x, w[0], w[0] + w[2]);
  const cy = clamp(y, w[1], w[1] + w[3]);
  return (x - cx) * (x - cx) + (y - cy) * (y - cy) <= r * r;
}

function isFree(x, y, walls, r) {
  if (x < r || y < r || x > W - r || y > H - r) return false;
  for (let i = 0; i < walls.length; i++) {
    if (circleHitsRect(x, y, r, walls[i])) return false;
  }
  return true;
}

function losClear(x1, y1, x2, y2, walls) {
  const dx = x2 - x1, dy = y2 - y1;
  const len = Math.hypot(dx, dy);
  const steps = Math.ceil(len / 12);
  for (let i = 1; i < steps; i++) {
    const t = i / steps;
    const x = x1 + dx * t, y = y1 + dy * t;
    for (let j = 0; j < walls.length; j++) {
      if (pointInRect(x, y, walls[j])) return false;
    }
  }
  return true;
}

function cellOf(x, y) {
  const c = clamp(Math.floor(x / CELL), 0, COLS - 1);
  const r = clamp(Math.floor(y / CELL), 0, ROWS - 1);
  return r * COLS + c;
}

function cellCenter(idx) {
  const c = idx % COLS, r = (idx / COLS) | 0;
  return { x: c * CELL + CELL / 2, y: r * CELL + CELL / 2 };
}

function buildBlocked(walls) {
  const b = new Uint8Array(N);
  for (let r = 0; r < ROWS; r++) {
    for (let c = 0; c < COLS; c++) {
      const x = c * CELL + CELL / 2, y = r * CELL + CELL / 2;
      if (!isFree(x, y, walls, PATH_R)) b[r * COLS + c] = 1;
    }
  }
  return b;
}

function nearestFreeCell(x, y) {
  const start = cellOf(x, y);
  if (!blocked[start]) return start;
  for (let rad = 1; rad < 8; rad++) {
    for (let dr = -rad; dr <= rad; dr++) {
      for (let dc = -rad; dc <= rad; dc++) {
        if (Math.abs(dr) !== rad && Math.abs(dc) !== rad) continue;
        const c = (start % COLS) + dc;
        const r = ((start / COLS) | 0) + dr;
        if (c >= 0 && c < COLS && r >= 0 && r < ROWS) {
          const idx = r * COLS + c;
          if (!blocked[idx]) return idx;
        }
      }
    }
  }
  return -1;
}

function bfs(sx, sy, gx, gy) {
  const s = nearestFreeCell(sx, sy);
  const g = nearestFreeCell(gx, gy);
  if (s < 0 || g < 0) return null;
  const parent = new Int32Array(N);
  parent.fill(-1);
  const queue = new Int32Array(N);
  let qh = 0, qt = 0;
  queue[qt++] = s;
  parent[s] = s;
  while (qh < qt) {
    const cur = queue[qh++];
    if (cur === g) break;
    const c = cur % COLS, r = (cur / COLS) | 0;
    const nb = [
      c > 0 ? cur - 1 : -1,
      c < COLS - 1 ? cur + 1 : -1,
      r > 0 ? cur - COLS : -1,
      r < ROWS - 1 ? cur + COLS : -1
    ];
    for (let k = 0; k < 4; k++) {
      const n = nb[k];
      if (n >= 0 && parent[n] === -1 && !blocked[n]) {
        parent[n] = cur;
        queue[qt++] = n;
      }
    }
  }
  if (parent[g] === -1) return null;
  const rev = [];
  let cur = g;
  while (cur !== s) {
    rev.push(cur);
    cur = parent[cur];
  }
  rev.reverse();
  const pts = [];
  for (let i = 0; i < rev.length; i++) {
    if (i === 0 || i === rev.length - 1 || (rev[i] - rev[i - 1] !== rev[i + 1] - rev[i - 1])) {
      pts.push(cellCenter(rev[i]));
    }
  }
  return pts;
}

function chooseGoal(self, target, walls) {
  const dx = target.x - self.x, dy = target.y - self.y;
  const d = Math.hypot(dx, dy) || 1;
  const ux = dx / d, uy = dy / d;
  let best = null, bestScore = Infinity;
  for (let ring = 0; ring <= 2; ring++) {
    const base = ring === 0 ? 280 : (ring === 1 ? 220 : 340);
    for (let i = 0; i < 16; i++) {
      const a = Math.atan2(uy, ux) + (i / 16) * Math.PI * 2;
      const gx = target.x - Math.cos(a) * base;
      const gy = target.y - Math.sin(a) * base;
      if (!isFree(gx, gy, walls, PATH_R)) continue;
      if (!losClear(gx, gy, target.x, target.y, walls)) continue;
      const pd = dist(self.x, self.y, gx, gy);
      const td = dist(gx, gy, target.x, target.y);
      let score = pd + Math.abs(td - 280) * 0.8;
      if (ring === 0) score -= 60;
      if (score < bestScore) {
        bestScore = score;
        best = { x: gx, y: gy };
      }
    }
    if (best) break;
  }
  if (!best) {
    best = { x: target.x - ux * 280, y: target.y - uy * 280 };
  }
  return best;
}

function pickTarget(self, enemies, walls) {
  let best = null, bestScore = Infinity;
  for (const e of enemies) {
    const d = dist(self.x, self.y, e.x, e.y);
    const see = losClear(self.x, self.y, e.x, e.y, walls);
    let score = d * (see ? 0.75 : 1.35);
    if (e.power === 'shield') score += 120;
    if (score < bestScore) { bestScore = score; best = e; }
  }
  return best;
}

function usefulItem(self, it) {
  if (self.power === 'shield') return it.type !== 'shield';
  if (it.type === 'shield') return true;
  if (it.type === 'rapid' || it.type === 'big' || it.type === 'boost') return true;
  return false;
}

function pickItem(self, items) {
  let best = null, bd = Infinity;
  for (const it of items) {
    if (!usefulItem(self, it)) continue;
    const d = dist(self.x, self.y, it.x, it.y);
    if (d < bd) { bd = d; best = it; }
  }
  return best;
}

function leadPoint(self, e) {
  const p = prev[e.id];
  let vx = 0, vy = 0;
  if (p) {
    vx = e.x - p.x;
    vy = e.y - p.y;
  }
  const d = dist(self.x, self.y, e.x, e.y);
  const t = d / BULLET_SPEED;
  return { x: e.x + vx * t, y: e.y + vy * t };
}

function bulletThreat(self, bullets) {
  let threat = null, bestT = Infinity;
  for (const b of bullets) {
    if (b.owner === self.id && !b.bounced) continue;
    const rx = self.x - b.x, ry = self.y - b.y;
    const vv = b.vx * b.vx + b.vy * b.vy;
    if (vv < 1) continue;
    const t = -(rx * b.vx + ry * b.vy) / vv;
    if (t < 0 || t > 22) continue;
    const cx = b.x + b.vx * t - self.x;
    const cy = b.y + b.vy * t - self.y;
    const rr = TANK_R + b.radius + 14;
    if (cx * cx + cy * cy < rr * rr && t < bestT) {
      bestT = t;
      threat = { x: b.vx, y: b.vy, t };
    }
  }
  return threat;
}

function followPath(self) {
  while (pathIndex < path.length) {
    const p = path[pathIndex];
    if (dist(self.x, self.y, p.x, p.y) < 26) pathIndex++;
    else break;
  }
  if (pathIndex >= path.length) return { move: 0, turn: 0, arrived: true };
  const p = path[pathIndex];
  const want = Math.atan2(p.y - self.y, p.x - self.x);
  const off = wrap(want - self.heading);
  return {
    move: Math.abs(off) < 0.9 ? 1 : 0,
    turn: clamp(off / 0.17, -1, 1),
    arrived: false
  };
}

function decide(state) {
  const self = state.self;
  const walls = state.walls;
  const tick = state.tick;

  if (tick < lastTick) {
    path = []; pathIndex = 0; nextPlan = 0; prev = {}; stuck = 0;
  }
  lastTick = tick;

  if (!blocked || tick >= nextPlan) {
    blocked = buildBlocked(walls);
  }

  const threat = bulletThreat(self, state.bullets || []);
  const target = pickTarget(self, state.enemies || [], walls);
  const item = pickItem(self, state.items || []);

  let goal = null;
  let aimPoint = null;
  let wantFire = false;

  if (target) {
    const see = losClear(self.x, self.y, target.x, target.y, walls);
    if (see) {
      aimPoint = leadPoint(self, target);
      wantFire = true;
    } else {
      goal = chooseGoal(self, target, walls);
    }
  }

  if (!threat && item && (!target || dist(self.x, self.y, item.x, item.y) < 260 || !goal)) {
    goal = { x: item.x, y: item.y };
  }

  if (threat) {
    const tx = -threat.y, ty = threat.x;
    const side = (self.x - (state.bullets.find(b => b.owner !== self.id && b.bounced)?.x || 0)) >= 0 ? 1 : -1;
    const want = Math.atan2(ty * side, tx * side);
    const off = wrap(want - self.heading);
    return {
      move: 1,
      turn: clamp(off / 0.17, -1, 1),
      aim: self.aim,
      fire: false
    };
  }

  if (tick >= nextPlan || pathIndex >= path.length) {
    if (goal) {
      const np = bfs(self.x, self.y, goal.x, goal.y);
      if (np) { path = np; pathIndex = 0; }
    }
    nextPlan = tick + 10;
  }

  let mv = 0, tr = 0;
  if (goal) {
    const f = followPath(self);
    mv = f.move; tr = f.turn;
    if (reverseUntil > tick) {
      mv = -1;
      tr = clamp(wrap(Math.atan2(self.y - lastY, self.x - lastX) - self.heading) / 0.17, -1, 1);
    }
  } else if (target && aimPoint) {
    const d = dist(self.x, self.y, target.x, target.y);
    const ang = Math.atan2(target.y - self.y, target.x - self.x);
    if (d < 190) {
      const back = ang + Math.PI;
      tr = clamp(wrap(back - self.heading) / 0.17, -1, 1);
      mv = Math.abs(wrap(back - self.heading)) < 0.8 ? 1 : 0;
    } else if (d > 460) {
      tr = clamp(wrap(ang - self.heading) / 0.17, -1, 1);
      mv = Math.abs(wrap(ang - self.heading)) < 0.8 ? 1 : 0;
    } else {
      const strafe = ang + Math.PI / 2 * strafeSign;
      tr = clamp(wrap(strafe - self.heading) / 0.17, -1, 1);
      mv = Math.abs(wrap(strafe - self.heading)) < 0.9 ? 0.45 : 0;
    }
  }

  const moved = dist(self.x, self.y, lastX, lastY);
  if (mv > 0.4 && moved < 0.6) {
    stuck++;
    if (stuck > 18) {
      reverseUntil = tick + 8;
      nextPlan = 0;
      strafeSign *= -1;
      stuck = 0;
    }
  } else {
    stuck = Math.max(0, stuck - 2);
  }
  lastX = self.x; lastY = self.y;

  let aim = self.aim;
  let fire = false;
  if (aimPoint) {
    aim = Math.atan2(aimPoint.y - self.y, aimPoint.x - self.x);
    const err = Math.abs(wrap(aim - self.aim));
    fire = wantFire && (self.cooldown || 0) <= 0 && err < 0.11;
  }

  const out = { move: clamp(mv, -1, 1), turn: clamp(tr, -1, 1), aim, fire };

  for (const e of state.enemies || []) {
    prev[e.id] = { x: e.x, y: e.y };
  }
  return out;
}
