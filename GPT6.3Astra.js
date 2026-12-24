// @name 弧光
// ArcLight | 20 Hz，角度沿屏幕坐标顺时针增加。
// 只保留本局的几何缓存、路线、短期速度估计和上一步动作。
var arcLight = (function () {
  "use strict";
  const PI = Math.PI,
    TAU = PI * 2,
    TURN = 0.17,
    SHOT = 19;
  // 预测未来 16 帧。按炮口距车心约 21 像素估算新发射的子弹。
  const H = 16,
    MUZZLE = 21;
  const { sin, cos, atan2, sqrt, abs, min, max, floor } = Math;
  const clamp = (x, a, b) => max(a, min(b, x));
  const wrap = (x) => x - TAU * floor((x + PI) / TAU);
  const steer = (a) => clamp(wrap(a) / TURN, -1, 1);
  const len = (x, y) => sqrt(x * x + y * y);
  const dist = (a, b) => len(b.x - a.x, b.y - a.y);
  const bearing = (a, b) => atan2(b.y - a.y, b.x - a.x);
  const sign = (x) => (x < 0 ? -1 : 1);
  const shield = (e) => e.power === "shield" && e.powerLeft > 0;
  let W, D, walls, bins, stride, grid, route, hist, last, jam, retreat;
  let me, foes, tick, speed, focus, hand, fired, threats, nThreat, stalled, bypass;
  let banks, bankTarget, bankPause, protecting;

  function reset(s) {
    W = s.width || 1200;
    D = s.height || 720;
    walls = (s.walls || []).map((w) => ({ l: w[0], t: w[1], r: w[0] + w[2], b: w[1] + w[3] }));
    stride = Math.ceil(W / 40);
    bins = Array.from({ length: stride * Math.ceil(D / 40) }, () => []);
    for (const w of walls) {
      for (let j = max(0, floor((w.t - 17) / 40)); j <= floor(min(D - 1, w.b + 17) / 40); j++)
        for (let i = max(0, floor((w.l - 17) / 40)); i <= floor(min(W - 1, w.r + 17) / 40); i++)
          bins[j * stride + i].push(w);
    }
    grid = makeGrid();
    route = null;
    hist = new Map();
    last = null;
    jam = retreat = fired = 0;
    stalled = bypass = banks = bankPause = 0;
    bankTarget = undefined;
    focus = undefined;
    hand = Math.random() < 0.5 ? -1 : 1;
  }

  // 车身用圆作局部碰撞测试。滑墙时允许另一轴继续移动。
  function free(x, y) {
    if (x < 16 || y < 16 || x > W - 16 || y > D - 16) return false;
    const list = bins[floor(y / 40) * stride + floor(x / 40)];
    for (let i = 0; i < list.length; i++) {
      const w = list[i],
        dx = max(0, w.l - x, x - w.r),
        dy = max(0, w.t - y, y - w.b);
      if (dx * dx + dy * dy < 255.9999) return false;
    }
    return true;
  }

  // 线段与膨胀矩形的分离轴测试。步行留出车宽，射线只留弹丸半径。
  function clear(x, y, X, Y, pad) {
    const dx = X - x,
      dy = Y - y,
      ax = min(x, X) - pad,
      bx = max(x, X) + pad;
    const ay = min(y, Y) - pad,
      by = max(y, Y) + pad;
    for (let i = 0; i < walls.length; i++) {
      const w = walls[i];
      if (w.l > bx || w.r < ax || w.t > by || w.b < ay) continue;
      const u = dx * (w.t + w.b - 2 * y) - dy * (w.l + w.r - 2 * x);
      if (abs(u) <= abs(dx) * (w.b - w.t + 2 * pad) + abs(dy) * (w.r - w.l + 2 * pad)) return false;
    }
    return true;
  }

  // 取最近一次撞墙距离和反射轴，速度方向 (u,v) 已归一化。
  function ray(x, y, u, v, r, limit) {
    let d = limit,
      axis = 0;
    const tx = u > 0 ? (W - r - x) / u : u < 0 ? (r - x) / u : Infinity;
    const ty = v > 0 ? (D - r - y) / v : v < 0 ? (r - y) / v : Infinity;
    if (tx < d) {
      d = tx;
      axis = 1;
    }
    if (ty < d) {
      d = ty;
      axis = 2;
    }
    const ax = min(x, x + u * d) - r,
      bx = max(x, x + u * d) + r;
    const ay = min(y, y + v * d) - r,
      by = max(y, y + v * d) + r;
    for (let i = 0; i < walls.length; i++) {
      const w = walls[i];
      if (w.l > bx || w.r < ax || w.t > by || w.b < ay) continue;
      let a = -Infinity,
        b = Infinity,
        c = -Infinity,
        e = Infinity;
      if (u > 0) {
        a = (w.l - r - x) / u;
        b = (w.r + r - x) / u;
      } else if (u < 0) {
        a = (w.r + r - x) / u;
        b = (w.l - r - x) / u;
      }
      if (v > 0) {
        c = (w.t - r - y) / v;
        e = (w.b + r - y) / v;
      } else if (v < 0) {
        c = (w.b + r - y) / v;
        e = (w.t - r - y) / v;
      }
      const k = max(a, c);
      if (k < -0.00001 || k >= d || k > min(b, e)) continue;
      d = k;
      axis = a > c ? 1 : 2;
    }
    return { d: max(0, d), axis: axis };
  }

  // 常规网格每 10 像素一个采样点。给自定义地图的窄缝补中心线。
  function samples(span, low, high) {
    const a = [],
      starts = [0],
      ends = [span];
    for (let p = 5; p < span; p += 10) a.push(p);
    for (const w of walls) {
      starts.push(w[high]);
      ends.push(w[low]);
    }
    const extras = new Set();
    for (const p of starts)
      for (const q of ends) {
        if (q - p < 32 || q - p > 43) continue;
        const mid = (p + q) / 2;
        if (abs((mid % 10) - 5) > (q - p - 32) * 0.5 - 0.5) extras.add(mid);
      }
    for (const p of extras) if (a.length < 190 && !a.includes(p)) a.push(p);
    a.sort((x, y) => x - y);
    return [-100].concat(a, span + 100);
  }
  function makeGrid() {
    const X = samples(W, "l", "r"),
      Y = samples(D, "t", "b");
    const w = X.length,
      h = Y.length,
      size = w * h;
    const open = new Uint8Array(size);
    for (let y = 1; y < h - 1; y++)
      for (let x = 1; x < w - 1; x++) {
        if (X[x] >= 16 && X[x] <= W - 16 && Y[y] >= 16 && Y[y] <= D - 16) open[y * w + x] = 1;
      }
    for (const b of walls) {
      let i = 1,
        j = 1;
      while (X[i] < b.l - 15.999) i++;
      while (Y[j] < b.t - 15.999) j++;
      let k = i;
      while (X[k] <= b.r + 15.999) k++;
      for (; Y[j] <= b.b + 15.999; j++) open.fill(0, j * w + i, j * w + k);
    }
    return {
      X,
      Y,
      w,
      h,
      open,
      prev: new Int32Array(size),
      cost: new Int32Array(size),
      q: new Int32Array(size),
      dirs: [-1, 1, -w, w],
    };
  }
  function nearest(a, p) {
    let i = 1;
    while (i + 2 < a.length && a[i] + a[i + 1] < 2 * p) i++;
    return i;
  }
  function anchor(t) {
    const { X, Y, w, h, open } = grid;
    const x = nearest(X, t.x),
      y = nearest(Y, t.y);
    if (open[y * w + x]) return y * w + x;
    let k = -1,
      best = Infinity;
    for (let j = max(1, y - 4); j <= min(y + 4, h - 2); j++)
      for (let i = max(1, x - 4); i <= min(x + 4, w - 2); i++) {
        const d = (X[i] - t.x) ** 2 + (Y[j] - t.y) ** 2;
        if (open[j * w + i] && d < best && clear(t.x, t.y, X[i], Y[j], 0)) {
          best = d;
          k = j * w + i;
        }
      }
    return k;
  }
  function cell(k) {
    return { x: grid.X[k % grid.w], y: grid.Y[floor(k / grid.w)] };
  }
  const worth = { shield: 1.65, big: 1.15, spread: 1.1, rapid: 0.88, boost: 0.58 };
  function plan(items) {
    // 从自己做一次广度优先搜索，所有敌人、道具共用同一棵路径树。
    const { open, q, prev, cost, dirs } = grid;
    const src = anchor(me);
    let head = 0,
      tail = 0;
    cost.fill(-1);
    if (src >= 0) {
      q[tail++] = src;
      cost[src] = 0;
    }
    while (head < tail) {
      const k = q[head++],
        d = cost[k] + 1;
      for (let i = 0; i < 4; i++) {
        const n = k + dirs[i];
        if (open[n] && cost[n] === -1) {
          q[tail++] = n;
          cost[n] = d;
          prev[n] = k;
        }
      }
    }
    let end = -1,
      target = null,
      best = Infinity,
      isItem = false;
    for (const e of foes) {
      const k = anchor(e),
        d = dist(me, e);
      if (k < 0 || cost[k] < 0) continue;
      const v =
        cost[k] * 7.8 +
        0.16 * d +
        (shield(e) ? 85 : 0) -
        (focus === e.id ? 48 : 0) -
        (clear(me.x, me.y, e.x, e.y, 0) ? 75 : 0);
      if (v < best) {
        end = k;
        target = e;
        best = v;
      }
    }
    if (!target) {
      // 分隔的区域中，寻找能隔缝射击的可达点。
      let pick = Infinity;
      for (const e of foes) {
        for (let j = 0; j < tail; j += 3) {
          const k = q[j],
            p = cell(k),
            d = dist(p, e);
          let v = d + 1.3 * cost[k];
          if (v - 420 >= pick) continue;
          if (clear(p.x, p.y, e.x, e.y, 0.2)) v -= 420;
          if (v < pick) {
            pick = v;
            target = e;
            end = k;
          }
        }
      }
      best = target ? cost[end] * 9 + 80 : 1500;
    }
    const held = me.power
      ? (worth[me.power] || 0) *
        (me.power === "big" || me.power === "spread" ? 0.55 + 0.15 * me.powerLeft : min(1, me.powerLeft / 60))
      : 0;
    for (const it of items) {
      const k = anchor(it),
        value = (worth[it.type] || 0.45) - held;
      if (k < 0 || cost[k] < 0 || value < 0.12) continue;
      const v = cost[k] * 9 - 160 * value - (route && route.item && dist(route.target, it) < 1 ? 50 : 0);
      if (v < best && v < 275) {
        end = k;
        target = it;
        best = v;
        isItem = true;
      }
    }
    if (!target) target = foes[0];
    const path = [];
    if (end !== -1) for (let k = end; k !== src; k = prev[k]) path.push(cell(k));
    if (!isItem) focus = target.id;
    return { target: target, item: isItem, path: path, time: tick };
  }
  function guide(items) {
    const vanished =
      route &&
      (route.item
        ? !items.some((i) => dist(i, route.target) < 1)
        : !foes.some((e) => e.id === route.target.id));
    if (!route || vanished || tick - route.time >= 11 || (items.length && tick % 100 === 0))
      route = plan(items);
    const t = route.item ? route.target : foes.find((e) => e.id === route.target.id) || route.target;
    if (clear(me.x, me.y, t.x, t.y, 16.15)) return t;
    const p = route.path;
    while (p.length > 1 && dist(me, p[p.length - 1]) < 6) p.pop();
    // 路点按终点到起点存放，尽量跳过能直接驶过的中间节点。
    for (let i = max(0, p.length - 92); i < p.length; i++) {
      const a = p[i];
      if (clear(me.x, me.y, a.x, a.y, 16.1)) {
        p.length = i + 1;
        return a;
      }
    }
    if (p.length) return p[p.length - 1];
    return t;
  }

  // 尽量别在转场时把剩余时间较长的护盾换掉。
  function keepShield(wp, items) {
    protecting = false;
    if (!shield(me) || me.powerLeft < 33 || !items.length) return wp;
    const d = dist(me, wp),
      a = bearing(me, wp),
      u = cos(a),
      v = sin(a);
    for (const it of items) {
      if (it.type === "shield") continue;
      const x = it.x - me.x,
        y = it.y - me.y,
        along = x * u + y * v,
        side = x * v - y * u;
      if (along <= 0 || along > min(112, d + 14) || abs(side) >= 30) continue;
      const dir = abs(side) < 0.01 ? hand : sign(side);
      for (const j of [dir, -dir]) {
        const X = it.x - v * j * 37 - u * 13,
          Y = it.y + u * j * 37 - v * 13;
        if (free(X, Y) && clear(me.x, me.y, X, Y, 16)) {
          protecting = true;
          return { x: X, y: Y };
        }
      }
    }
    return wp;
  }

  // 以最近一次真实位移为主，转弯、急停后迅速降低旧速度的权重。
  function observe(e) {
    const old = hist.get(e.id),
      h = { x: e.x, y: e.y, a: e.heading, time: tick, vx: 0, vy: 0, spin: 0, run: 0 };
    if (old && tick === old.time + 1) {
      const dx = e.x - old.x,
        dy = e.y - old.y;
      const steady = len(dx - old.vx, dy - old.vy) < 1.15;
      const k = steady ? 0.24 : 0.03;
      h.vx = dx * (1 - k) + old.vx * k;
      h.vy = dy * (1 - k) + old.vy * k;
      h.spin = 0.55 * wrap(e.heading - old.a) + 0.45 * old.spin;
      h.run = steady ? min(old.run + 1, 24) : 0;
    }
    hist.set(e.id, h);
  }
  function future(e, d) {
    const h = hist.get(e.id);
    if (abs(h.vx) + abs(h.vy) < 0.06) return { x: e.x, y: e.y };
    const t = clamp((d - MUZZLE) / SHOT + 0.25, 0.65, 38);
    const angle = h.spin * min(t, 7) * 0.4;
    let dt = t * clamp(1.02 - max(0, t - 7 - h.run * 0.6) * 0.038, 0.32, 1);
    if (t > 10 && fired % 4 === 3 && h.run < 8) dt *= 0.38;
    const dx = dt * (h.vx * cos(angle) - h.vy * sin(angle));
    const dy = dt * (h.vy * cos(angle) + h.vx * sin(angle));
    const X = clamp(e.x + dx, 16, W - 16),
      Y = clamp(e.y + dy, 16, D - 16);
    if (free(X, Y) && clear(e.x, e.y, X, Y, 15.9)) return { x: X, y: Y };
    let x = e.x,
      y = e.y;
    const n = Math.ceil(max(abs(dx), abs(dy)) / 5);
    for (let i = 0; i < n; i++) {
      if (free(x + dx / n, y)) x += dx / n;
      if (free(x, y + dy / n)) y += dy / n;
    }
    return { x, y };
  }

  // 镜像法求一次反弹的解。校验第一段实际撞到的平面及反射后的视线。
  function attack(r) {
    let best = null,
      value = Infinity;
    for (const e of foes) {
      const d = dist(me, e);
      const fee = (e.id === focus ? -16 : 0) + (shield(e) ? 94 : 0) - min(10, e.cooldown || 0) * 2;
      let p = future(e, d);
      p = future(e, dist(me, p));
      let edge = 0;
      if (!clear(me.x, me.y, p.x, p.y, r + 0.05)) {
        if (clear(me.x, me.y, e.x, e.y, r + 0.05)) p = e;
        else {
          // 墙角只露出一部分车身时，瞄向露出的侧缘。
          if (d > 315 || bypass > 0) continue;
          const a = bearing(me, p);
          for (const v of r ? [10, -10, 17, -17, 22, -22] : [8, -8, 13, -13]) {
            const x = p.x - sin(a) * v,
              y = p.y + cos(a) * v;
            if (clear(me.x, me.y, x, y, r + 0.45)) {
              p = { x, y };
              edge = abs(v);
              break;
            }
          }
          if (!edge) continue;
        }
      }
      const a = bearing(me, p),
        v = d + fee + abs(wrap(a - me.heading)) * 78;
      if (v < value) {
        value = v;
        best = { e, x: p.x, y: p.y, d: dist(me, p), a, bank: 0, edge };
      }
    }
    if ((best && best.d < 340) || me.cooldown > 3 || bypass > 0) return best;
    for (const e of foes) {
      const d = dist(me, e);
      if (d > 465 || d + 125 > value || (e.id === bankTarget && tick < bankPause)) continue;
      const p = future(e, d + 65);
      function tryFace(axis, f, lo, hi, s) {
        const xSide = axis === 1;
        const c0 = xSide ? me.x : me.y,
          c1 = xSide ? p.x : p.y;
        if ((c0 - f) * s < 10 || (c1 - f) * s < 0) return;
        const X = xSide ? 2 * f - p.x : p.x,
          Y = xSide ? p.y : 2 * f - p.y;
        const dx = X - me.x,
          dy = Y - me.y,
          L = len(dx, dy);
        if (L > 510 || L + 125 >= value) return;
        const t = (f - c0) / ((xSide ? X : Y) - c0);
        const x = me.x + t * dx,
          y = me.y + t * dy,
          c = xSide ? y : x;
        if (c < lo + 1 || c > hi - 1 || L * t < MUZZLE + 4) return;
        const a = atan2(dy, dx),
          diff = abs(wrap(a - me.heading));
        const v = L + 125 + diff * 98 + (shield(e) ? 80 : 0);
        if (v >= value || (diff > 1.6 && L > 260)) return;
        const hit = ray(me.x, me.y, dx / L, dy / L, r, L * t + 1);
        if (hit.axis !== axis || abs(hit.d - L * t) > 0.05) return;
        if (!clear(x + (p.x - x) * 0.001, y + (p.y - y) * 0.001, p.x, p.y, r)) return;
        const bank = { e, x: X, y: Y, d: L, a, bank: axis, face: f };
        if (me.cooldown === 0 && !shotQuality(bank, me.x, me.y, a, r)) return;
        value = v;
        best = bank;
      }
      tryFace(1, r, 0, D, 1);
      tryFace(1, W - r, 0, D, -1);
      tryFace(2, r, 0, W, 1);
      tryFace(2, D - r, 0, W, -1);
      for (const w of walls) {
        if (w.l > me.x + 500 || w.r < me.x - 500 || w.t > me.y + 500 || w.b < me.y - 500) continue;
        if (me.x < w.l) tryFace(1, w.l - r, w.t - r, w.b + r, -1);
        if (me.x > w.r) tryFace(1, w.r + r, w.t - r, w.b + r, 1);
        if (me.y < w.t) tryFace(2, w.t - r, w.l - r, w.r + r, -1);
        if (me.y > w.b) tryFace(2, w.b + r, w.l - r, w.r + r, 1);
      }
    }
    return best;
  }
  function returnsSoon(x, y, a, r, limit) {
    let u = cos(a),
      v = sin(a),
      X = x,
      Y = y,
      total = 0;
    for (let i = 0; i < 4; i++) {
      const h = ray(X, Y, u, v, r, limit - total);
      if (i > 0) {
        const t = clamp((x - X) * u + (y - Y) * v, 0, h.d);
        if ((X + u * t - x) ** 2 + (Y + v * t - y) ** 2 < (18 + r) ** 2) return true;
      }
      if (!h.axis) break;
      total += h.d;
      X += h.d * u;
      Y += h.d * v;
      if (h.axis === 1) u = -u;
      else v = -v;
      X += u * 0.001;
      Y += v * 0.001;
    }
    return false;
  }
  // 对转向、平移之后的炮口重新验算，散射的两翼也要检查。
  function shotQuality(t, x, y, a, r) {
    if (!t || me.cooldown > 0) return 0;
    const dx = t.x - x,
      dy = t.y - y;
    let diff = wrap(atan2(dy, dx) - a),
      side = 0;
    if (me.power === "spread" && abs(diff) > 0.1) {
      side = sign(diff) * 0.2;
      diff -= side;
    }
    const miss = len(dx, dy) * abs(sin(diff)),
      tol = t.edge ? max(1, 13 + r - t.edge) : (t.bank ? 9 : 13) + r;
    if (abs(diff) > 0.55 || miss > tol) return 0;
    const u = cos(a + side),
      v = sin(a + side),
      along = dx * u + dy * v;
    const hit = ray(x, y, u, v, r, along);
    if (t.bank) {
      const X = x + u * hit.d,
        Y = y + v * hit.d;
      if (hit.axis !== t.bank || abs((hit.axis === 1 ? X : Y) - t.face) > 0.1 || hit.d < MUZZLE + 2) return 0;
      const U = t.bank === 1 ? -u : u,
        V = t.bank === 2 ? -v : v;
      if (ray(X + U * 0.01, Y + V * 0.01, U, V, r, max(0, along - hit.d - 8)).axis) return 0;
    } else if (hit.axis && hit.d < along - 6) return 0;
    if (returnsSoon(x, y, a + side, r, min(along + 4, 182))) return 0;
    if (me.power === "spread") {
      for (let j = -1; j <= 1; j++) if (j * 0.2 !== side && returnsSoon(x, y, a + j * 0.2, 0, 170)) return 0;
    }
    return 1 - 0.32 * (miss / tol) ** 2;
  }

  // 把整条弹道按帧和撞墙事件切开。每个候选动作共用同一份弹道。
  function trace(x, y, u, v, rate, start, end, r, own, virtual) {
    let t = start;
    for (let bounce = 0; t < end - 1e-6 && bounce <= 9; bounce++) {
      const h = ray(x, y, u, v, r, (end - t) * rate);
      const stop = min(end, t + h.d / rate);
      if (!own || bounce > 0) {
        const vx = u * rate,
          vy = v * rate;
        for (let f = floor(t); f < stop; f++) {
          const a = max(t, f),
            b = min(f + 1, stop);
          const X = x + vx * (a - t),
            Y = y + vy * (a - t);
          const reach = 42 + r + speed * (f + 1) + rate;
          if ((me.x - X) ** 2 + (me.y - Y) ** 2 > reach * reach) continue;
          const dx = vx * (b - a),
            dy = vy * (b - a);
          threats[f].push({
            x: X,
            y: Y,
            dx,
            dy,
            inv: 1 / max(0.000001, dx * dx + dy * dy),
            r,
            soft: virtual,
            extra: bounce > 0 ? 2.2 : 0,
          });
          nThreat++;
        }
      }
      if (!h.axis || virtual) break;
      x += u * h.d;
      y += v * h.d;
      if (h.axis === 1) u = -u;
      else v = -v;
      x += u * 0.001;
      y += v * 0.001;
      t = stop;
    }
  }
  function forecast(bullets) {
    threats = Array.from({ length: H }, () => []);
    nThreat = 0;
    for (const b of bullets) {
      const rate = len(b.vx, b.vy),
        end = min(H, b.life == null ? 100 : b.life),
        r = b.radius || 0;
      if (rate < 0.01 || dist(me, b) > (rate + speed) * end + 44 + r) continue;
      trace(b.x, b.y, b.vx / rate, b.vy / rate, rate, 0, end, r, b.owner === me.id && !b.bounced, 0);
    }
    // 预判敌人最早可能开火的时刻。虚拟子弹只影响走位，优先规避实弹。
    if (shield(me)) return;
    for (const e of foes) {
      const d = dist(e, me);
      if (d > 340 || e.cooldown > 5) continue;
      const a = bearing(e, me),
        r = e.power === "big" ? 10 : 0;
      const delta = max(0, abs(wrap(a - e.heading)) - (e.power === "spread" ? 0.2 : 0));
      const delay = max(e.cooldown || 0, Math.ceil(delta / TURN) - 1, 0);
      if (delay > 5 || !clear(e.x, e.y, me.x, me.y, r)) continue;
      const mult = (1 - delay * 0.127) * (foes.length === 1 && d < 143 && me.cooldown === 0 ? 0.45 : 1);
      const spread = e.power === "spread" ? 1 : 0;
      for (let i = -spread; i <= spread; i++) {
        const u = cos(a + i * 0.2),
          v = sin(a + i * 0.2);
        trace(e.x + u * MUZZLE, e.y + v * MUZZLE, u, v, SHOT, delay, H, r, false, mult * (i ? 0.65 : 1));
      }
    }
  }

  // 预测沿路点驶出遮挡的位置，让炮口在露头前转向对方。
  function peek(wp, dir) {
    if (me.cooldown > 6 || bypass > 0) return null;
    const u = cos(dir),
      v = sin(dir),
      reach = min(43, dist(me, wp) + 5);
    let best = 245,
      pick = null;
    for (const e of foes) {
      const d = dist(me, e);
      if (d > best) continue;
      for (let j = 5; j <= reach; j += 5) {
        const x = me.x + j * u,
          y = me.y + j * v;
        if (!clear(x, y, e.x, e.y, 0.1)) continue;
        const gun = atan2(e.y - y, e.x - x);
        const rev = abs(wrap(dir - gun)) > PI / 2;
        const toward = wrap(dir + (rev ? PI : 0) - gun);
        const deviation = clamp(j * 0.042, 0.28, 1.5);
        const aim = wrap(gun + clamp(toward, -deviation, deviation) - me.heading);
        const move = (rev ? -1 : 1) * (abs(aim) > 0.77 ? 0 : abs(aim) > 0.38 ? 0.55 : 1);
        best = d;
        pick = { aim, move, turn: steer(aim), engage: false };
        break;
      }
    }
    return pick;
  }
  function intent(t, wp) {
    const dir = bearing(me, wp),
      diff = wrap(dir - me.heading);
    if (!t && !retreat) {
      const cover = peek(wp, dir);
      if (cover) return cover;
    }
    let reverse = abs(diff) > 2.22 && (!t || me.cooldown > 4);
    let aim = reverse ? wrap(diff + PI) : diff;
    let move = (reverse ? -1 : 1) * (abs(aim) < 0.54 ? 1 : abs(aim) < 0.92 ? 0.42 : 0);
    if (abs(aim) > 0.2 && dist(me, wp) < 8) move *= 0.55;
    let engage = false;
    if (t) {
      const rel = wrap(t.a - me.heading),
        d = dist(me, t.e);
      const toGun = abs(wrap(bearing(t.e, me) - t.e.heading));
      const exposed = toGun < 0.48 && t.e.cooldown < 4 && !shield(me);
      const ready = me.cooldown <= max(1, Math.ceil(abs(rel) / TURN));
      const shopping = (route.item || protecting) && d > (route.target.type === "shield" ? 175 : 225);
      const local = !t.bank && d < 315 && !shopping;
      const breakAim = t.bank && (me.cooldown > 1 || (abs(rel) > 1.2 && d > 230));
      if (!shopping && !breakAim && (ready || local)) {
        engage = true;
        aim = rel;
        if (abs(rel) > 0.95) move = abs(rel) > 2.25 && d > 210 ? -1 : 0;
        else if (t.bank) move = 0;
        else if (shield(me) || t.e.cooldown >= 6 || toGun > 1.25) move = 1;
        else if ((exposed && d < 235) || d < 115) move = -1;
        else move = 1;
        // 装填期间给车头留出横移角度，同时预留转回目标的时间。
        if (local && me.cooldown > 2 && !ready && !shield(me)) {
          const side = abs(rel) > 0.18 ? -sign(rel) : hand;
          aim = wrap(rel + side * min(1.2, (me.cooldown - 1) * TURN));
          if (d < 215 && exposed) move = -1;
        }
      }
    }
    if (retreat > 0 && !engage) {
      move = retreat > 2 ? -last.blockedMove : 0;
      aim = abs(aim) < 0.22 ? hand * 0.55 : aim;
    }
    return { move, turn: steer(aim), aim, engage };
  }

  // 短时滚动模拟。准备好的一炮、直驶、急转、反向脱离以及刹车
  // 都可以成为第一步。后续每帧依据真实弹道重新求解。
  function choose(t, wp, r) {
    const want = intent(t, wp),
      ready = t && me.cooldown <= 0;
    let best = -Infinity,
      action = { move: 0, turn: 0, fire: false };
    const protectedNow = shield(me);
    const ga = want.turn,
      aimTurn = t ? steer(t.a - me.heading) : 0;
    const coarse = nThreat > 460;
    const horizon = nThreat ? H : 1;
    const dangerScale = protectedNow ? 0.11 : 1;
    const fireValue = t ? (t.bank ? 106 : t.d < 125 ? 310 : t.d < 235 ? 193 : 138) : 0;
    const near = foes.filter((e) => dist(e, me) < 130);
    function candidate(m, z, follow, steps, after, normal) {
      let x = me.x,
        y = me.y,
        a = me.heading;
      let cost = abs(m - want.move) * 9 + abs(z - ga) * 13;
      if (last) cost += 2 * abs(m - last.move) + 1.1 * abs(z - last.turn);
      if (z * hand < 0) cost += 0.24;
      let real = 0,
        ghost = 0,
        sum = 0,
        hit = 0,
        quality = 0;
      let firstX = 0,
        firstY = 0;
      for (let f = 0; f < horizon; f++) {
        const rot = f === 0 ? z : f < steps ? follow : 0;
        a += TURN * rot;
        const s = (f === 0 ? m : after) * speed;
        const oldX = x,
          oldY = y,
          X = x + cos(a) * s,
          Y = y + sin(a) * s;
        if (free(X, y)) x = X;
        if (free(x, Y)) y = Y;
        for (let j = 0; j < near.length; j++) {
          const e = near[j];
          if ((x - e.x) ** 2 + (y - e.y) ** 2 < 1023.9) {
            x = oldX;
            y = oldY;
            break;
          }
        }
        if (!f) {
          firstX = x;
          firstY = y;
          if (ready) quality = shotQuality(t, x, y, a, r);
          if (abs(s) > 1 && (x - oldX) ** 2 + (y - oldY) ** 2 < 0.3) cost += 5;
        }
        const list = threats[f];
        for (let j = 0; j < list.length; j++) {
          const b = list[j],
            dx = x - b.x,
            dy = y - b.y;
          const q = clamp((dx * b.dx + dy * b.dy) * b.inv, 0, 1);
          const px = dx - q * b.dx,
            py = dy - q * b.dy;
          const d2 = px * px + py * py;
          if (d2 > (40 + b.r) ** 2) continue;
          const gap = sqrt(d2) - 16 - b.r;
          if (b.soft) {
            const p = clamp((9 - gap) / 19, 0, 1);
            ghost = max(ghost, b.soft * p * (f < 9 ? 159 : 159 - (f - 9) * 15));
          } else {
            const g = gap - b.extra;
            const weight = 1 - 0.035 * f;
            const risk =
              (g < 0
                ? 760 + min(16, -g) * 21
                : g < 2.3
                  ? 310 - 98 * g
                  : g < 7
                    ? 80 - 12 * (g - 2.3)
                    : max(0, (18 - g) * 2.1)) * weight;
            real = max(real, risk);
            sum += risk * 0.075;
            if (gap <= 0.12 && !hit) hit = 1 + f;
          }
        }
      }
      if (hit) cost += dangerScale * (6000 + (H - hit) * 212);
      cost += dangerScale * (real + sum) + ghost;
      if (nThreat) {
        const toward = dist(me, wp) - len(wp.x - x, wp.y - y);
        if (!want.engage) cost -= toward * 0.11;
        if (normal) cost -= 2;
      }
      if (t && quality > 0) cost -= fireValue * quality;
      if (t && want.engage) {
        const error = abs(wrap(atan2(t.y - firstY, t.x - firstX) - me.heading - z * TURN));
        cost += min(1, error) * (me.cooldown <= 1 ? 28 : 5);
      }
      if (-cost > best) {
        best = -cost;
        action = { move: m, turn: z, fire: quality > 0 };
      }
    }
    const steps = clamp(Math.round(abs(want.aim) / TURN), 1, H);
    candidate(want.move, ga, ga, steps, want.move, true);
    if (ready || nThreat)
      for (const m of [-1, 1, 0]) {
        candidate(m, ga, ga, steps, m, true);
        if (ready && abs(aimTurn - ga) > 0.01) candidate(m, aimTurn, 0, 1, m, false);
      }
    if (nThreat) {
      for (const m of [1, -1]) {
        candidate(m, 0, 0, H, m, false);
        for (const z of [-1, 1]) {
          candidate(m, z, z, 8, m, false);
          candidate(m, z, z, 3, m, false);
          candidate(m, ga, z, 9, m, false);
          if (ready && abs(aimTurn - ga) > 0.01) candidate(m, aimTurn, z, 9, m, false);
          if (coarse) continue;
          candidate(m, z, z, H, m, false);
          candidate(m, z * 0.5, z * 0.5, 10, m, false);
          candidate(0, ga, z, 8, m, false);
          candidate(m, z, z, 6, -m, false);
          candidate(m, ga, z, 4, m, false);
        }
      }
    }
    return action;
  }

  return function (s) {
    tick = s.tick || 0;
    if (!grid || !tick || (last && last.tick >= tick)) reset(s);
    me = s.self;
    foes = s.enemies || [];
    speed = me.power === "boost" ? 6 : 4;
    if (!foes.length) return { move: 0, turn: 0, fire: false };
    let blockedMove = last ? last.blockedMove : 1;
    if (last && retreat === 0 && abs(last.move) > 0.4 && dist(me, last) < 0.6) {
      if (++jam >= 4) {
        retreat = 6;
        jam = 0;
        blockedMove = sign(last.move);
        hand = -hand;
        route = null;
        last.blockedMove = blockedMove;
      }
    } else jam = 0;
    if (bypass > 0) bypass--;
    if (last && dist(me, last) < 0.45 && !last.fire && !me.cooldown) {
      if (++stalled >= 22) {
        bypass = 24;
        route = null;
        stalled = 0;
      }
    } else stalled = 0;
    for (const e of foes) observe(e);
    const items = s.items || [],
      wp = keepShield(guide(items), items),
      r = me.power === "big" ? 10 : 0;
    const t = attack(r);
    forecast(s.bullets || []);
    const a = choose(t, wp, r);
    if (a.fire) {
      fired++;
      if (t.bank) {
        if (bankTarget !== t.e.id) {
          bankTarget = t.e.id;
          banks = 0;
          bankPause = 0;
        }
        // 连续反弹射击仍未消灭同一目标，换位寻找直射窗口。
        if (++banks >= 3) {
          banks = 0;
          bankPause = tick + 56;
        }
      } else banks = 0;
    }
    if (retreat > 0 && --retreat === 0) route = null;
    last = { tick, x: me.x, y: me.y, move: a.move, turn: a.turn, fire: a.fire, blockedMove };
    return a;
  };
})();

function decide(state) {
  return arcLight(state);
}
