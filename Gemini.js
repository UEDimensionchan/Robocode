// @name Gemini
'use strict';

// ============================================================
// Gemini Tank Arena AI
// Pure standard JS for QuickJS sandbox (no external APIs)
// ============================================================

var _inited = false;
var _W = 1200;
var _H = 720;
var _TANK_R = 16;
var _BULLET_SPD = 19;

// Spatial hash for walls (40x40 buckets)
var _HASH_SZ = 40;
var _HC = 30;
var _HR = 18;
var _buckets = null;
var _rayBuckets = null;
var _wx0 = null, _wy0 = null, _wx1 = null, _wy1 = null;
var _nWalls = 0;
var _seenWall = null;
var _seenStamp = 1;

// Navigation graph (30x30 grid = 960 + up to 160 narrow-gap portal nodes)
var _NAV_SZ = 30;
var _NC = 40;
var _NR = 24;
var _NGRID = 960;
var _MAX_NODES = 1120;
var _nNodes = 960;
var _nodeX = null;
var _nodeY = null;
var _nodeClr = null;
var _walkable = null;
var _adjMask = null;
var _adjCost = null;
var _extraAdj = null;

// Dijkstra reusable buffers
var _distArr = null;
var _parentArr = null;
var _closedArr = null;
var _heapNode = null;
var _heapDist = null;
var _badCellUntil = null;
var _extraCellCost = null;
var _targetFlag = null;
var _lastDijkstraTick = -999;
var _lastSelfCell = -1;

// Per-match state memory
var _enemyHist = Object.create(null);
var _posHistX = new Float64Array(16);
var _posHistY = new Float64Array(16);
var _posHistMove = new Float64Array(16);
var _posHistIdx = 0;
var _posHistCount = 0;
var _stuckTimer = 0;
var _stuckDirX = 0;
var _stuckDirY = 0;
var _revMode = false;

// Fire-timing calibration (true = rotates turret before fire, false = fires before rotate)
var _fireAfterAim = null;
var _pendingShot = null;

// Preallocated scalar out variables
var _px = 0, _py = 0;
var _rcT = 0, _rcNx = 0, _rcNy = 0, _rcHit = false;

// Threat segment pool
var _MAX_SEGS = 256;
var _segX0 = new Float64Array(_MAX_SEGS);
var _segY0 = new Float64Array(_MAX_SEGS);
var _segX1 = new Float64Array(_MAX_SEGS);
var _segY1 = new Float64Array(_MAX_SEGS);
var _segT0 = new Float64Array(_MAX_SEGS);
var _segT1 = new Float64Array(_MAX_SEGS);
var _segRad = new Float64Array(_MAX_SEGS);
var _segPhantom = new Uint8Array(_MAX_SEGS);
var _nSegs = 0;

function _wrap(a) {
  a = (a + Math.PI) % (Math.PI * 2);
  if (a < 0) a += Math.PI * 2;
  return a - Math.PI;
}

function _clamp(v, lo, hi) {
  return v < lo ? lo : v > hi ? hi : v;
}

function _isClear(x, y, r) {
  if (x < r || x > _W - r || y < r || y > _H - r) return false;
  var bx = (x / _HASH_SZ) | 0;
  var by = (y / _HASH_SZ) | 0;
  if (bx < 0) bx = 0; else if (bx >= _HC) bx = _HC - 1;
  if (by < 0) by = 0; else if (by >= _HR) by = _HR - 1;
  var list = _buckets[by * _HC + bx];
  if (!list) return true;
  var r2 = r * r;
  for (var i = 0; i < list.length; i++) {
    var wi = list[i];
    var x0 = _wx0[wi], y0 = _wy0[wi], x1 = _wx1[wi], y1 = _wy1[wi];
    var cx = x < x0 ? x0 : (x > x1 ? x1 : x);
    var cy = y < y0 ? y0 : (y > y1 ? y1 : y);
    var dx = x - cx, dy = y - cy;
    if (dx * dx + dy * dy < r2) return false;
  }
  return true;
}

function _clearanceAt(x, y) {
  var best = x;
  if (_W - x < best) best = _W - x;
  if (y < best) best = y;
  if (_H - y < best) best = _H - y;
  if (best <= 0) return 0;
  var bx = (x / _HASH_SZ) | 0;
  var by = (y / _HASH_SZ) | 0;
  if (bx < 0) bx = 0; else if (bx >= _HC) bx = _HC - 1;
  if (by < 0) by = 0; else if (by >= _HR) by = _HR - 1;
  var list = _buckets[by * _HC + bx];
  if (!list) return best > 40 ? 40 : best;
  var best2 = best * best;
  for (var i = 0; i < list.length; i++) {
    var wi = list[i];
    var x0 = _wx0[wi], y0 = _wy0[wi], x1 = _wx1[wi], y1 = _wy1[wi];
    var cx = x < x0 ? x0 : (x > x1 ? x1 : x);
    var cy = y < y0 ? y0 : (y > y1 ? y1 : y);
    var dx = x - cx, dy = y - cy;
    var d2 = dx * dx + dy * dy;
    if (d2 < best2) best2 = d2;
  }
  var d = Math.sqrt(best2);
  return d > 40 ? 40 : d;
}

function _pushOutInto(x, y, r) {
  if (x < r) x = r; else if (x > _W - r) x = _W - r;
  if (y < r) y = r; else if (y > _H - r) y = _H - r;
  var bx = (x / _HASH_SZ) | 0;
  var by = (y / _HASH_SZ) | 0;
  if (bx < 0) bx = 0; else if (bx >= _HC) bx = _HC - 1;
  if (by < 0) by = 0; else if (by >= _HR) by = _HR - 1;
  var list = _buckets[by * _HC + bx];
  if (list) {
    var r2 = r * r;
    for (var i = 0; i < list.length; i++) {
      var wi = list[i];
      var x0 = _wx0[wi], y0 = _wy0[wi], x1 = _wx1[wi], y1 = _wy1[wi];
      var cx = x < x0 ? x0 : (x > x1 ? x1 : x);
      var cy = y < y0 ? y0 : (y > y1 ? y1 : y);
      var dx = x - cx, dy = y - cy;
      var d2 = dx * dx + dy * dy;
      if (d2 < r2) {
        if (d2 > 1e-8) {
          var d = Math.sqrt(d2);
          var push = r - d;
          x += (dx / d) * push;
          y += (dy / d) * push;
        } else {
          var dl = x - x0, dr = x1 - x, dt = y - y0, db = y1 - y;
          var m = dl < dr ? dl : dr;
          if (dt < m) m = dt;
          if (db < m) m = db;
          if (m === dl) x = x0 - r;
          else if (m === dr) x = x1 + r;
          else if (m === dt) y = y0 - r;
          else y = y1 + r;
        }
      }
    }
    if (x < r) x = r; else if (x > _W - r) x = _W - r;
    if (y < r) y = r; else if (y > _H - r) y = _H - r;
  }
  _px = x; _py = y;
}

function _segmentClear(x1, y1, x2, y2, r, checkEnds) {
  if (checkEnds && (!_isClear(x1, y1, r) || !_isClear(x2, y2, r))) return false;
  var dx = x2 - x1, dy = y2 - y1;
  var dist = Math.sqrt(dx * dx + dy * dy);
  if (dist < 1e-6) return true;
  var steps = Math.ceil(dist / 10.5);
  var inv = 1 / steps;
  for (var s = 1; s < steps; s++) {
    var t = s * inv;
    if (!_isClear(x1 + dx * t, y1 + dy * t, r)) return false;
  }
  return true;
}

function _castRay(ox, oy, dx, dy, maxDist, pad) {
  var bestT = maxDist;
  var bestNx = 0, bestNy = 0;
  var hit = false;

  if (dx < -1e-9) {
    var tb = (pad - ox) / dx;
    if (tb >= 0 && tb < bestT) { bestT = tb; bestNx = 1; bestNy = 0; hit = true; }
  } else if (dx > 1e-9) {
    var tb2 = (_W - pad - ox) / dx;
    if (tb2 >= 0 && tb2 < bestT) { bestT = tb2; bestNx = -1; bestNy = 0; hit = true; }
  }
  if (dy < -1e-9) {
    var tb3 = (pad - oy) / dy;
    if (tb3 >= 0 && tb3 < bestT) { bestT = tb3; bestNx = 0; bestNy = 1; hit = true; }
  } else if (dy > 1e-9) {
    var tb4 = (_H - pad - oy) / dy;
    if (tb4 >= 0 && tb4 < bestT) { bestT = tb4; bestNx = 0; bestNy = -1; hit = true; }
  }

  if (_nWalls > 0) {
    _seenStamp++;
    if (_seenStamp > 1000000000) {
      _seenStamp = 1;
      for (var z = 0; z < _nWalls; z++) _seenWall[z] = 0;
    }

    var gx = (ox / _HASH_SZ) | 0;
    var gy = (oy / _HASH_SZ) | 0;
    if (gx < 0) gx = 0; else if (gx >= _HC) gx = _HC - 1;
    if (gy < 0) gy = 0; else if (gy >= _HR) gy = _HR - 1;

    var stepX = dx > 0 ? 1 : -1;
    var stepY = dy > 0 ? 1 : -1;
    var tDeltaX = Math.abs(dx) > 1e-9 ? _HASH_SZ / Math.abs(dx) : 1e12;
    var tDeltaY = Math.abs(dy) > 1e-9 ? _HASH_SZ / Math.abs(dy) : 1e12;
    var tMaxX = dx > 1e-9 ? ((gx + 1) * _HASH_SZ - ox) / dx : (dx < -1e-9 ? (gx * _HASH_SZ - ox) / dx : 1e12);
    var tMaxY = dy > 1e-9 ? ((gy + 1) * _HASH_SZ - oy) / dy : (dy < -1e-9 ? (gy * _HASH_SZ - oy) / dy : 1e12);

    var invDx = Math.abs(dx) > 1e-12 ? 1 / dx : 0;
    var invDy = Math.abs(dy) > 1e-12 ? 1 / dy : 0;
    var buckets = pad > 0 ? _buckets : _rayBuckets;

    for (var iter = 0; iter < 55; iter++) {
      var list = buckets[gy * _HC + gx];
      if (list) {
        for (var i = 0; i < list.length; i++) {
          var wi = list[i];
          if (_seenWall[wi] === _seenStamp) continue;
          _seenWall[wi] = _seenStamp;

          var x0 = _wx0[wi] - pad, y0 = _wy0[wi] - pad;
          var x1 = _wx1[wi] + pad, y1 = _wy1[wi] + pad;
          var tmin = 0, tmax = bestT, nx = 0, ny = 0;

          if (invDx === 0) {
            if (ox < x0 || ox > x1) continue;
          } else {
            var a1 = (x0 - ox) * invDx, a2 = (x1 - ox) * invDx;
            var snx = -1;
            if (a1 > a2) { var tmp = a1; a1 = a2; a2 = tmp; snx = 1; }
            if (a1 > tmin) { tmin = a1; nx = snx; ny = 0; }
            if (a2 < tmax) tmax = a2;
            if (tmin > tmax) continue;
          }

          if (invDy === 0) {
            if (oy < y0 || oy > y1) continue;
          } else {
            var b1 = (y0 - oy) * invDy, b2 = (y1 - oy) * invDy;
            var sny = -1;
            if (b1 > b2) { var tmp2 = b1; b1 = b2; b2 = tmp2; sny = 1; }
            if (b1 > tmin) { tmin = b1; nx = 0; ny = sny; }
            if (b2 < tmax) tmax = b2;
            if (tmin > tmax) continue;
          }

          if (tmin >= 0 && tmin < bestT) {
            bestT = tmin;
            bestNx = nx;
            bestNy = ny;
            hit = true;
          }
        }
      }

      var nextCellT = tMaxX < tMaxY ? tMaxX : tMaxY;
      if (nextCellT > bestT) break;
      if (tMaxX < tMaxY) {
        tMaxX += tDeltaX;
        gx += stepX;
        if (gx < 0 || gx >= _HC) break;
      } else {
        tMaxY += tDeltaY;
        gy += stepY;
        if (gy < 0 || gy >= _HR) break;
      }
    }
  }

  _rcT = bestT;
  _rcNx = bestNx;
  _rcNy = bestNy;
  _rcHit = hit;
}

function _hasBulletLOS(x1, y1, x2, y2, pad) {
  var dx = x2 - x1, dy = y2 - y1;
  var d = Math.sqrt(dx * dx + dy * dy);
  if (d < 1e-6) return true;
  _castRay(x1, y1, dx / d, dy / d, d, pad);
  return !_rcHit;
}

// ============================================================
// Map Initialization (Spatial Hash + Nav Grid + Portal Nodes)
// ============================================================
function _initMap(state) {
  _W = state.width || 1200;
  _H = state.height || 720;
  _HC = Math.ceil(_W / _HASH_SZ);
  _HR = Math.ceil(_H / _HASH_SZ);
  _NC = Math.ceil(_W / _NAV_SZ);
  _NR = Math.ceil(_H / _NAV_SZ);
  _NGRID = _NC * _NR;
  _MAX_NODES = _NGRID + 160;
  _nNodes = _NGRID;

  var walls = state.walls || [];
  _nWalls = walls.length;
  _wx0 = new Float64Array(_nWalls);
  _wy0 = new Float64Array(_nWalls);
  _wx1 = new Float64Array(_nWalls);
  _wy1 = new Float64Array(_nWalls);
  _seenWall = new Uint32Array(_nWalls);

  var nHash = _HC * _HR;
  _buckets = new Array(nHash);
  _rayBuckets = new Array(nHash);

  for (var i = 0; i < _nWalls; i++) {
    var w = walls[i];
    var x0 = w[0], y0 = w[1], x1 = w[0] + w[2], y1 = w[1] + w[3];
    _wx0[i] = x0; _wy0[i] = y0; _wx1[i] = x1; _wy1[i] = y1;

    var bx0 = ((x0 - 24) / _HASH_SZ) | 0; if (bx0 < 0) bx0 = 0;
    var by0 = ((y0 - 24) / _HASH_SZ) | 0; if (by0 < 0) by0 = 0;
    var bx1 = ((x1 + 24) / _HASH_SZ) | 0; if (bx1 >= _HC) bx1 = _HC - 1;
    var by1 = ((y1 + 24) / _HASH_SZ) | 0; if (by1 >= _HR) by1 = _HR - 1;
    for (var by = by0; by <= by1; by++) {
      var row = by * _HC;
      for (var bx = bx0; bx <= bx1; bx++) {
        var idx = row + bx;
        if (!_buckets[idx]) _buckets[idx] = [i];
        else _buckets[idx].push(i);
      }
    }

    var rx0 = ((x0 - 1) / _HASH_SZ) | 0; if (rx0 < 0) rx0 = 0;
    var ry0 = ((y0 - 1) / _HASH_SZ) | 0; if (ry0 < 0) ry0 = 0;
    var rx1 = ((x1 + 1) / _HASH_SZ) | 0; if (rx1 >= _HC) rx1 = _HC - 1;
    var ry1 = ((y1 + 1) / _HASH_SZ) | 0; if (ry1 >= _HR) ry1 = _HR - 1;
    for (var ry = ry0; ry <= ry1; ry++) {
      var rrow = ry * _HC;
      for (var rx = rx0; rx <= rx1; rx++) {
        var ridx = rrow + rx;
        if (!_rayBuckets[ridx]) _rayBuckets[ridx] = [i];
        else _rayBuckets[ridx].push(i);
      }
    }
  }

  _nodeX = new Float64Array(_MAX_NODES);
  _nodeY = new Float64Array(_MAX_NODES);
  _nodeClr = new Float32Array(_MAX_NODES);
  _walkable = new Uint8Array(_MAX_NODES);
  _adjMask = new Uint8Array(_NGRID);
  _adjCost = new Float32Array(_NGRID * 8);
  _extraAdj = new Array(_MAX_NODES);
  _distArr = new Float64Array(_MAX_NODES);
  _parentArr = new Int32Array(_MAX_NODES);
  _closedArr = new Uint8Array(_MAX_NODES);
  _heapNode = new Int32Array(_MAX_NODES * 2);
  _heapDist = new Float64Array(_MAX_NODES * 2);
  _badCellUntil = new Int32Array(_MAX_NODES);
  _extraCellCost = new Float32Array(_MAX_NODES);
  _targetFlag = new Uint8Array(_MAX_NODES);

  // 1. Initialize regular 30x30 grid centers (fast-path open buckets)
  for (var gy = 0; gy < _NR; gy++) {
    var cy = gy * _NAV_SZ + _NAV_SZ * 0.5;
    var rby = ((cy / _HASH_SZ) | 0) * _HC;
    var borderY = cy < 40 ? cy : (_H - cy < 40 ? _H - cy : 40);
    for (var gx = 0; gx < _NC; gx++) {
      var cidx = gy * _NC + gx;
      var cx = gx * _NAV_SZ + _NAV_SZ * 0.5;
      _nodeX[cidx] = cx;
      _nodeY[cidx] = cy;
      var clr;
      if (borderY >= 40 && cx >= 40 && cx <= _W - 40 && !_buckets[rby + ((cx / _HASH_SZ) | 0)]) {
        clr = 40;
      } else {
        clr = _clearanceAt(cx, cy);
      }
      _nodeClr[cidx] = clr;
      if (clr >= 16.8) _walkable[cidx] = 1;
    }
  }

  // 2. Local nudge for blocked cells near wall edges
  var offs = [-9, 0, 9];
  for (var c = 0; c < _NGRID; c++) {
    if (_walkable[c]) continue;
    var cx0 = _nodeX[c], cy0 = _nodeY[c];
    if (_nodeClr[c] < 6) continue;
    var bestClr = _nodeClr[c], bestX = cx0, bestY = cy0;
    for (var oy_i = 0; oy_i < 3; oy_i++) {
      for (var ox_i = 0; ox_i < 3; ox_i++) {
        if (ox_i === 1 && oy_i === 1) continue;
        var nx = cx0 + offs[ox_i], ny = cy0 + offs[oy_i];
        var nclr = _clearanceAt(nx, ny);
        if (nclr > bestClr) { bestClr = nclr; bestX = nx; bestY = ny; }
      }
    }
    if (bestClr >= 16.4) {
      _nodeX[c] = bestX;
      _nodeY[c] = bestY;
      _nodeClr[c] = bestClr;
      _walkable[c] = 1;
    }
  }

  // 3. Precompute 8-neighbor grid edges with inline 2-or-3 point clearance checks
  var dxs = [1, 1, 0, -1];
  var dys = [0, 1, 1, 1];
  var r2Edge = 16.25 * 16.25;
  for (var gy2 = 0; gy2 < _NR; gy2++) {
    for (var gx2 = 0; gx2 < _NC; gx2++) {
      var u = gy2 * _NC + gx2;
      if (!_walkable[u]) continue;
      var ux = _nodeX[u], uy = _nodeY[u];
      var fastOpen = (_nodeClr[u] >= 40);
      for (var dir = 0; dir < 4; dir++) {
        var nx2 = gx2 + dxs[dir], ny2 = gy2 + dys[dir];
        if (nx2 < 0 || nx2 >= _NC || ny2 < 0 || ny2 >= _NR) continue;
        var v = ny2 * _NC + nx2;
        if (!_walkable[v]) continue;
        var vx = _nodeX[v], vy = _nodeY[v];
        var ok = true;
        if (!(fastOpen && _nodeClr[v] >= 40)) {
          // Check 2 interior points (at 1/3 and 2/3) for cardinal, 3 points for diagonal
          var nSteps = (dir & 1) ? 4 : 3;
          for (var st = 1; st < nSteps; st++) {
            var frac = st / nSteps;
            var px = ux + (vx - ux) * frac;
            var py = uy + (vy - uy) * frac;
            if (px < 16.25 || px > _W - 16.25 || py < 16.25 || py > _H - 16.25) { ok = false; break; }
            var bbx = (px / _HASH_SZ) | 0, bby = (py / _HASH_SZ) | 0;
            var blist = _buckets[bby * _HC + bbx];
            if (blist) {
              for (var wi2 = 0; wi2 < blist.length; wi2++) {
                var widx = blist[wi2];
                var wx0 = _wx0[widx], wy0 = _wy0[widx], wx1 = _wx1[widx], wy1 = _wy1[widx];
                var qx = px < wx0 ? wx0 : (px > wx1 ? wx1 : px);
                var qy = py < wy0 ? wy0 : (py > wy1 ? wy1 : py);
                if ((px - qx) * (px - qx) + (py - qy) * (py - qy) < r2Edge) { ok = false; break; }
              }
              if (!ok) break;
            }
          }
        }
        if (ok) {
          var baseCost = Math.sqrt((vx - ux) * (vx - ux) + (vy - uy) * (vy - uy));
          var penU = _nodeClr[u] < 20 ? (20 - _nodeClr[u]) * 1.4 : 0;
          var penV = _nodeClr[v] < 20 ? (20 - _nodeClr[v]) * 1.4 : 0;
          var opp = (dir + 4) & 7;
          _adjMask[u] |= (1 << dir);
          _adjCost[u * 8 + dir] = baseCost + penV;
          _adjMask[v] |= (1 << opp);
          _adjCost[v * 8 + opp] = baseCost + penU;
        }
      }
    }
  }

  // 4. Add explicit narrow-gap Portal Nodes ONLY for tight gaps (33..52px) where 30px grid could straddle
  function addPortal(px, py) {
    if (_nNodes >= _MAX_NODES) return;
    if (px < 16.3 || px > _W - 16.3 || py < 16.3 || py > _H - 16.3) return;
    var clr = _clearanceAt(px, py);
    if (clr < 16.25) return;
    for (var pi = _NGRID; pi < _nNodes; pi++) {
      var dxp = _nodeX[pi] - px, dyp = _nodeY[pi] - py;
      if (dxp * dxp + dyp * dyp < 225) return;
    }
    var pIdx = _nNodes++;
    _nodeX[pIdx] = px;
    _nodeY[pIdx] = py;
    _nodeClr[pIdx] = clr;
    _walkable[pIdx] = 1;
    _extraAdj[pIdx] = [];

    var penP = clr < 20 ? (20 - clr) * 1.4 : 0;
    var pgx = _clamp((px / _NAV_SZ) | 0, 0, _NC - 1);
    var pgy = _clamp((py / _NAV_SZ) | 0, 0, _NR - 1);
    for (var dy = -2; dy <= 2; dy++) {
      for (var dx = -2; dx <= 2; dx++) {
        var ngx = pgx + dx, ngy = pgy + dy;
        if (ngx < 0 || ngx >= _NC || ngy < 0 || ngy >= _NR) continue;
        var gIdx = ngy * _NC + ngx;
        if (!_walkable[gIdx]) continue;
        var d2 = (_nodeX[gIdx] - px) * (_nodeX[gIdx] - px) + (_nodeY[gIdx] - py) * (_nodeY[gIdx] - py);
        if (d2 > 58 * 58) continue;
        if (_segmentClear(px, py, _nodeX[gIdx], _nodeY[gIdx], 16.15, false)) {
          var cost = Math.sqrt(d2);
          var penG = _nodeClr[gIdx] < 20 ? (20 - _nodeClr[gIdx]) * 1.4 : 0;
          _extraAdj[pIdx].push(gIdx, cost + penG);
          if (!_extraAdj[gIdx]) _extraAdj[gIdx] = [];
          _extraAdj[gIdx].push(pIdx, cost + penP);
        }
      }
    }
    for (var pj = _NGRID; pj < pIdx; pj++) {
      var dp2 = (_nodeX[pj] - px) * (_nodeX[pj] - px) + (_nodeY[pj] - py) * (_nodeY[pj] - py);
      if (dp2 <= 55 * 55 && _segmentClear(px, py, _nodeX[pj], _nodeY[pj], 16.15, false)) {
        var pcost = Math.sqrt(dp2);
        var penJ = _nodeClr[pj] < 20 ? (20 - _nodeClr[pj]) * 1.4 : 0;
        _extraAdj[pIdx].push(pj, pcost + penJ);
        _extraAdj[pj].push(pIdx, pcost + penP);
      }
    }
  }

  for (var a = 0; a < _nWalls; a++) {
    var ax0 = _wx0[a], ay0 = _wy0[a], ax1 = _wx1[a], ay1 = _wy1[a];
    if (ax0 >= 33 && ax0 <= 52) {
      var mxL = ax0 * 0.5;
      for (var yy = Math.max(20, ay0 - 20); yy <= Math.min(_H - 20, ay1 + 20); yy += 26) addPortal(mxL, yy);
    }
    if (_W - ax1 >= 33 && _W - ax1 <= 52) {
      var mxR = (ax1 + _W) * 0.5;
      for (var yy2 = Math.max(20, ay0 - 20); yy2 <= Math.min(_H - 20, ay1 + 20); yy2 += 26) addPortal(mxR, yy2);
    }
    if (ay0 >= 33 && ay0 <= 52) {
      var myT = ay0 * 0.5;
      for (var xx = Math.max(20, ax0 - 20); xx <= Math.min(_W - 20, ax1 + 20); xx += 26) addPortal(xx, myT);
    }
    if (_H - ay1 >= 33 && _H - ay1 <= 52) {
      var myB = (ay1 + _H) * 0.5;
      for (var xx2 = Math.max(20, ax0 - 20); xx2 <= Math.min(_W - 20, ax1 + 20); xx2 += 26) addPortal(xx2, myB);
    }

    for (var b = a + 1; b < _nWalls; b++) {
      var bx0 = _wx0[b], by0 = _wy0[b], bx1 = _wx1[b], by1 = _wy1[b];
      var ox0 = ax0 > bx0 ? ax0 : bx0;
      var ox1 = ax1 < bx1 ? ax1 : bx1;
      if (ox1 >= ox0 - 15) {
        var gapY = 0, midY = 0;
        if (by0 > ay1) { gapY = by0 - ay1; midY = (ay1 + by0) * 0.5; }
        else if (ay0 > by1) { gapY = ay0 - by1; midY = (by1 + ay0) * 0.5; }
        if (gapY >= 33 && gapY <= 52) {
          var sx0 = Math.max(20, ox0 - 24), sx1 = Math.min(_W - 20, ox1 + 24);
          for (var px = sx0; px <= sx1; px += 26) addPortal(px, midY);
          addPortal(sx1, midY);
        }
      }
      var oy0 = ay0 > by0 ? ay0 : by0;
      var oy1 = ay1 < by1 ? ay1 : by1;
      if (oy1 >= oy0 - 15) {
        var gapX = 0, midX = 0;
        if (bx0 > ax1) { gapX = bx0 - ax1; midX = (ax1 + bx0) * 0.5; }
        else if (ax0 > bx1) { gapX = ax0 - bx1; midX = (bx1 + ax0) * 0.5; }
        if (gapX >= 33 && gapX <= 52) {
          var sy0 = Math.max(20, oy0 - 24), sy1 = Math.min(_H - 20, oy1 + 24);
          for (var py = sy0; py <= sy1; py += 26) addPortal(midX, py);
          addPortal(midX, sy1);
        }
      }
    }
  }

  _inited = true;
}

// ============================================================
// Inlined Binary Heap Dijkstra from Self (with Early Stop)
// ============================================================
var _dxs = [1, 1, 0, -1, -1, -1, 0, 1];
var _dys = [0, 1, 1, 1, 0, -1, -1, -1];

function _runDijkstra(sx, sy, tick, enemies, items, selfPower, selfPowerLeft) {
  for (var i = 0; i < _nNodes; i++) {
    _distArr[i] = 1e12;
    _parentArr[i] = -1;
    _closedArr[i] = 0;
    _extraCellCost[i] = _badCellUntil[i] > tick ? 220 : 0;
    _targetFlag[i] = 0;
  }

  // Mark target regions for early termination once all enemies & items are settled
  var remTargets = 0;
  for (var ei = 0; ei < enemies.length; ei++) {
    var e = enemies[ei];
    var egx = _clamp((e.x / _NAV_SZ) | 0, 0, _NC - 1);
    var egy = _clamp((e.y / _NAV_SZ) | 0, 0, _NR - 1);
    for (var dy = -2; dy <= 2; dy++) {
      for (var dx = -2; dx <= 2; dx++) {
        var cx = egx + dx, cy = egy + dy;
        if (cx >= 0 && cx < _NC && cy >= 0 && cy < _NR) {
          var ci = cy * _NC + cx;
          if (_walkable[ci] && !_targetFlag[ci]) { _targetFlag[ci] = 1; remTargets++; }
          if (dx >= -1 && dx <= 1 && dy >= -1 && dy <= 1) {
            var d2 = (_nodeX[ci] - e.x) * (_nodeX[ci] - e.x) + (_nodeY[ci] - e.y) * (_nodeY[ci] - e.y);
            if (d2 < 32 * 32) _extraCellCost[ci] += 180;
          }
        }
      }
    }
  }

  var avoidWeakItems = (selfPower === 'shield' && selfPowerLeft > 20);
  for (var ii = 0; ii < items.length; ii++) {
    var it = items[ii];
    var igx = _clamp((it.x / _NAV_SZ) | 0, 0, _NC - 1);
    var igy = _clamp((it.y / _NAV_SZ) | 0, 0, _NR - 1);
    for (var dy2 = -2; dy2 <= 2; dy2++) {
      for (var dx2 = -2; dx2 <= 2; dx2++) {
        var cx2 = igx + dx2, cy2 = igy + dy2;
        if (cx2 >= 0 && cx2 < _NC && cy2 >= 0 && cy2 < _NR) {
          var ci2 = cy2 * _NC + cx2;
          if (!avoidWeakItems && _walkable[ci2] && !_targetFlag[ci2]) { _targetFlag[ci2] = 1; remTargets++; }
          if (avoidWeakItems && !(it.type === 'shield' && selfPowerLeft < 50)) {
            if (dx2 >= -1 && dx2 <= 1 && dy2 >= -1 && dy2 <= 1) {
              var d2_2 = (_nodeX[ci2] - it.x) * (_nodeX[ci2] - it.x) + (_nodeY[ci2] - it.y) * (_nodeY[ci2] - it.y);
              if (d2_2 < 34 * 34) _extraCellCost[ci2] += 400;
            }
          }
        }
      }
    }
  }
  for (var piT = _NGRID; piT < _nNodes; piT++) {
    if (!_targetFlag[piT]) { _targetFlag[piT] = 1; remTargets++; }
  }

  var heapSize = 0;
  var sgx = _clamp((sx / _NAV_SZ) | 0, 0, _NC - 1);
  var sgy = _clamp((sy / _NAV_SZ) | 0, 0, _NR - 1);

  var seeded = 0;
  var clrReq = 16.05;
  for (var pass = 0; pass < 2 && seeded === 0; pass++) {
    if (pass === 1) clrReq = 15.1;
    for (var dy3 = -2; dy3 <= 2; dy3++) {
      for (var dx3 = -2; dx3 <= 2; dx3++) {
        var nx = sgx + dx3, ny = sgy + dy3;
        if (nx < 0 || nx >= _NC || ny < 0 || ny >= _NR) continue;
        var ni = ny * _NC + nx;
        if (!_walkable[ni]) continue;
        var px = _nodeX[ni], py = _nodeY[ni];
        var d = Math.sqrt((px - sx) * (px - sx) + (py - sy) * (py - sy));
        if (d <= 65 && _segmentClear(sx, sy, px, py, clrReq, false)) {
          _distArr[ni] = d;
          var hi = heapSize++;
          while (hi > 0) {
            var hp = (hi - 1) >> 1;
            if (_heapDist[hp] <= d) break;
            _heapNode[hi] = _heapNode[hp]; _heapDist[hi] = _heapDist[hp]; hi = hp;
          }
          _heapNode[hi] = ni; _heapDist[hi] = d;
          seeded++;
        }
      }
    }
    for (var pi = _NGRID; pi < _nNodes; pi++) {
      var dp = Math.sqrt((_nodeX[pi] - sx) * (_nodeX[pi] - sx) + (_nodeY[pi] - sy) * (_nodeY[pi] - sy));
      if (dp <= 58 && _segmentClear(sx, sy, _nodeX[pi], _nodeY[pi], clrReq, false)) {
        _distArr[pi] = dp;
        var hi2 = heapSize++;
        while (hi2 > 0) {
          var hp2 = (hi2 - 1) >> 1;
          if (_heapDist[hp2] <= dp) break;
          _heapNode[hi2] = _heapNode[hp2]; _heapDist[hi2] = _heapDist[hp2]; hi2 = hp2;
        }
        _heapNode[hi2] = pi; _heapDist[hi2] = dp;
        seeded++;
      }
    }
  }
  if (seeded === 0) {
    var bestNi = -1, bestD2 = 1e12;
    for (var i2 = 0; i2 < _nNodes; i2++) {
      if (!_walkable[i2]) continue;
      var d2_4 = (_nodeX[i2] - sx) * (_nodeX[i2] - sx) + (_nodeY[i2] - sy) * (_nodeY[i2] - sy);
      if (d2_4 < bestD2) { bestD2 = d2_4; bestNi = i2; }
    }
    if (bestNi >= 0) {
      var bd = Math.sqrt(bestD2);
      _distArr[bestNi] = bd;
      _heapNode[0] = bestNi; _heapDist[0] = bd; heapSize = 1;
    }
  }

  while (heapSize > 0) {
    var u = _heapNode[0];
    var hn = --heapSize;
    if (hn > 0) {
      var hnode = _heapNode[hn], hdist = _heapDist[hn];
      var hIdx = 0, half = hn >> 1;
      while (hIdx < half) {
        var hl = (hIdx << 1) + 1, hr = hl + 1;
        var hc = (hr < hn && _heapDist[hr] < _heapDist[hl]) ? hr : hl;
        if (_heapDist[hc] >= hdist) break;
        _heapNode[hIdx] = _heapNode[hc]; _heapDist[hIdx] = _heapDist[hc]; hIdx = hc;
      }
      _heapNode[hIdx] = hnode; _heapDist[hIdx] = hdist;
    }

    if (_closedArr[u]) continue;
    _closedArr[u] = 1;
    if (_targetFlag[u]) {
      if (--remTargets <= 0) break;
    }
    var du = _distArr[u];

    if (u < _NGRID) {
      var mask = _adjMask[u];
      if (mask) {
        var ugx = u % _NC, ugy = (u / _NC) | 0;
        var base = u * 8;
        for (var dir = 0; dir < 8; dir++) {
          if (!(mask & (1 << dir))) continue;
          var v = (ugy + _dys[dir]) * _NC + (ugx + _dxs[dir]);
          if (_closedArr[v]) continue;
          var nd = du + _adjCost[base + dir] + _extraCellCost[v];
          if (nd < _distArr[v]) {
            _distArr[v] = nd;
            _parentArr[v] = u;
            var pi2 = heapSize++;
            while (pi2 > 0) {
              var pp2 = (pi2 - 1) >> 1;
              if (_heapDist[pp2] <= nd) break;
              _heapNode[pi2] = _heapNode[pp2]; _heapDist[pi2] = _heapDist[pp2]; pi2 = pp2;
            }
            _heapNode[pi2] = v; _heapDist[pi2] = nd;
          }
        }
      }
    }

    var eList = _extraAdj[u];
    if (eList) {
      for (var ei2 = 0; ei2 < eList.length; ei2 += 2) {
        var v2 = eList[ei2];
        if (_closedArr[v2]) continue;
        var nd2 = du + eList[ei2 + 1] + _extraCellCost[v2];
        if (nd2 < _distArr[v2]) {
          _distArr[v2] = nd2;
          _parentArr[v2] = u;
          var pi3 = heapSize++;
          while (pi3 > 0) {
            var pp3 = (pi3 - 1) >> 1;
            if (_heapDist[pp3] <= nd2) break;
            _heapNode[pi3] = _heapNode[pp3]; _heapDist[pi3] = _heapDist[pp3]; pi3 = pp3;
          }
          _heapNode[pi3] = v2; _heapDist[pi3] = nd2;
        }
      }
    }
  }
}

function _bestGoalNode(tx, ty, needWalkClear) {
  var gx = _clamp((tx / _NAV_SZ) | 0, 0, _NC - 1);
  var gy = _clamp((ty / _NAV_SZ) | 0, 0, _NR - 1);
  var bestNode = -1, bestScore = 1e12, bestDist = 1e12;
  for (var dy = -2; dy <= 2; dy++) {
    for (var dx = -2; dx <= 2; dx++) {
      var nx = gx + dx, ny = gy + dy;
      if (nx < 0 || nx >= _NC || ny < 0 || ny >= _NR) continue;
      var ni = ny * _NC + nx;
      if (!_walkable[ni] || _distArr[ni] >= 1e11) continue;
      var px = _nodeX[ni], py = _nodeY[ni];
      var dEnd = Math.sqrt((px - tx) * (px - tx) + (py - ty) * (py - ty));
      var trueD = _distArr[ni] + dEnd;
      var clearEnd = needWalkClear ? _segmentClear(px, py, tx, ty, 15.6, false) : _hasBulletLOS(px, py, tx, ty, 0);
      var sc = trueD + (clearEnd ? 0 : 1e6);
      if (sc < bestScore) { bestScore = sc; bestNode = ni; bestDist = trueD; }
    }
  }
  for (var pi = _NGRID; pi < _nNodes; pi++) {
    if (_distArr[pi] >= 1e11) continue;
    var ppx = _nodeX[pi], ppy = _nodeY[pi];
    var dEndP = Math.sqrt((ppx - tx) * (ppx - tx) + (ppy - ty) * (ppy - ty));
    if (dEndP > 85) continue;
    var trueDP = _distArr[pi] + dEndP;
    var clearEndP = needWalkClear ? _segmentClear(ppx, ppy, tx, ty, 15.6, false) : _hasBulletLOS(ppx, ppy, tx, ty, 0);
    var scP = trueDP + (clearEndP ? 0 : 1e6);
    if (scP < bestScore) { bestScore = scP; bestNode = pi; bestDist = trueDP; }
  }
  return { node: bestNode, totalDist: bestDist };
}

function _getSmoothedWaypoint(sx, sy, goalNode, goalX, goalY) {
  if (goalNode < 0 || _distArr[goalNode] >= 1e11) return [goalX, goalY];
  if (_segmentClear(sx, sy, goalX, goalY, 17.2, true)) return [goalX, goalY];

  var chain = [];
  var cur = goalNode;
  var guard = 0;
  while (cur >= 0 && guard++ < 400) {
    chain.push(cur);
    cur = _parentArr[cur];
  }
  for (var i = 0; i < chain.length; i++) {
    var ni = chain[i];
    if (_segmentClear(sx, sy, _nodeX[ni], _nodeY[ni], 17.0, true)) {
      if (i === chain.length - 1) {
        var dLast = (_nodeX[ni] - sx) * (_nodeX[ni] - sx) + (_nodeY[ni] - sy) * (_nodeY[ni] - sy);
        if (dLast < 14 * 14) {
          if (chain.length >= 2) {
            var nextN = chain[chain.length - 2];
            return [_nodeX[nextN], _nodeY[nextN]];
          }
          return [goalX, goalY];
        }
      }
      return [_nodeX[ni], _nodeY[ni]];
    }
  }
  for (var j = 0; j < chain.length; j++) {
    var nj = chain[j];
    if (_segmentClear(sx, sy, _nodeX[nj], _nodeY[nj], 16.05, true)) {
      if (j === chain.length - 1) {
        var dLast2 = (_nodeX[nj] - sx) * (_nodeX[nj] - sx) + (_nodeY[nj] - sy) * (_nodeY[nj] - sy);
        if (dLast2 < 14 * 14) {
          if (chain.length >= 2) {
            var nextN2 = chain[chain.length - 2];
            return [_nodeX[nextN2], _nodeY[nextN2]];
          }
          return [goalX, goalY];
        }
      }
      return [_nodeX[nj], _nodeY[nj]];
    }
  }
  if (chain.length >= 2) {
    var last = chain[chain.length - 1];
    var dL = (_nodeX[last] - sx) * (_nodeX[last] - sx) + (_nodeY[last] - sy) * (_nodeY[last] - sy);
    if (dL < 14 * 14) {
      var nxt = chain[chain.length - 2];
      return [_nodeX[nxt], _nodeY[nxt]];
    }
    return [_nodeX[last], _nodeY[last]];
  }
  var only = chain[0];
  var dOnly = (_nodeX[only] - sx) * (_nodeX[only] - sx) + (_nodeY[only] - sy) * (_nodeY[only] - sy);
  if (dOnly < 14 * 14) return [goalX, goalY];
  return [_nodeX[only], _nodeY[only]];
}

// ============================================================
// Bullet Simulation & Trajectory Rollout Dodging
// ============================================================
function _distSegPtSq(ax, ay, bx, by, px, py) {
  var vx = bx - ax, vy = by - ay;
  var wx = px - ax, wy = py - ay;
  var c1 = wx * vx + wy * vy;
  if (c1 <= 0) return wx * wx + wy * wy;
  var c2 = vx * vx + vy * vy;
  if (c2 <= c1) { var dx = px - bx, dy = py - by; return dx * dx + dy * dy; }
  var t = c1 / c2;
  var qx = ax + t * vx, qy = ay + t * vy;
  var ex = px - qx, ey = py - qy;
  return ex * ex + ey * ey;
}

function _buildThreatSegments(self, enemies, bullets, maxSelfSpd) {
  _nSegs = 0;
  var sx = self.x, sy = self.y;
  var lookahead = 32;

  for (var i = 0; i < bullets.length && _nSegs < _MAX_SEGS - 4; i++) {
    var b = bullets[i];
    var spd = Math.sqrt(b.vx * b.vx + b.vy * b.vy);
    if (spd < 1e-5) continue;
    var maxT = b.life < lookahead ? b.life : lookahead;
    if (maxT <= 0) continue;

    var maxTravel = spd * maxT;
    var d0 = Math.sqrt((b.x - sx) * (b.x - sx) + (b.y - sy) * (b.y - sy));
    if (d0 > maxTravel + maxSelfSpd * maxT + 40) continue;

    var bx = b.x, by = b.y;
    var dx = b.vx / spd, dy = b.vy / spd;
    var remT = maxT;
    var curT = 0;
    var bounced = !!b.bounced;
    var isOwn = b.owner === self.id;
    var brad = b.radius || 0;

    for (var seg = 0; seg < 4 && remT > 0.05 && _nSegs < _MAX_SEGS; seg++) {
      _castRay(bx, by, dx, dy, remT * spd, 0);
      var hitDist = _rcT;
      var dt = hitDist / spd;
      var nx = bx + dx * hitDist;
      var ny = by + dy * hitDist;

      if (!isOwn || bounced) {
        var minReach = _TANK_R + brad + maxSelfSpd * (curT + dt) + 28;
        if (_distSegPtSq(bx, by, nx, ny, sx, sy) <= minReach * minReach) {
          var k = _nSegs++;
          _segX0[k] = bx; _segY0[k] = by;
          _segX1[k] = nx; _segY1[k] = ny;
          _segT0[k] = curT; _segT1[k] = curT + dt;
          _segRad[k] = brad;
          _segPhantom[k] = 0;
        }
      }

      if (!_rcHit) break;
      if (_rcNx !== 0) dx = -dx;
      if (_rcNy !== 0) dy = -dy;
      bx = nx + _rcNx * 0.1;
      by = ny + _rcNy * 0.1;
      curT += dt;
      remT -= dt;
      bounced = true;
    }
  }

  for (var ei = 0; ei < enemies.length && _nSegs < _MAX_SEGS; ei++) {
    var e = enemies[ei];
    var edx = sx - e.x, edy = sy - e.y;
    var ed = Math.sqrt(edx * edx + edy * edy);
    if (ed > 280 || e.cooldown > 2) continue;
    var angToMe = Math.atan2(edy, edx);
    if (Math.abs(_wrap(e.aim - angToMe)) > 0.28) continue;
    if (!_hasBulletLOS(e.x, e.y, sx, sy, 0)) continue;

    var pdx = Math.cos(e.aim), pdy = Math.sin(e.aim);
    var tDelay = e.cooldown;
    var pLen = Math.min(ed + 60, 260);
    _castRay(e.x, e.y, pdx, pdy, pLen, 0);
    var px1 = e.x + pdx * _rcT, py1 = e.y + pdy * _rcT;
    var k2 = _nSegs++;
    _segX0[k2] = e.x; _segY0[k2] = e.y;
    _segX1[k2] = px1; _segY1[k2] = py1;
    _segT0[k2] = tDelay; _segT1[k2] = tDelay + _rcT / _BULLET_SPD;
    _segRad[k2] = (e.power === 'big') ? 10 : 0;
    _segPhantom[k2] = 1;
  }
}

var _checkTimes = [1, 2, 3, 5, 8, 12, 17];

function _evalRollout(self, moveCmd, turnCmd, maxSpd, goalX, goalY, items, avoidItems) {
  var x = self.x, y = self.y, h = self.heading;
  var minRealClr = 1e9;
  var minPhantomClr = 1e9;
  var weightedDanger = 0;
  var firstHitT = 999;
  var wallStuckPen = 0;
  var itemPen = 0;

  var prevT = 0;
  var cosH = Math.cos(h), sinH = Math.sin(h);
  var turnDelta = turnCmd * 0.17;
  var stepMove = moveCmd * maxSpd;
  var expect = Math.abs(stepMove);

  for (var ci = 0; ci < _checkTimes.length; ci++) {
    var t = _checkTimes[ci];
    var steps = t - prevT;
    for (var s = 0; s < steps; s++) {
      if (turnDelta !== 0) {
        h = _wrap(h + turnDelta);
        cosH = Math.cos(h); sinH = Math.sin(h);
      }
      var nx = x + cosH * stepMove;
      var ny = y + sinH * stepMove;
      if (nx < 16 || nx > _W - 16 || ny < 16 || ny > _H - 16 ||
          _buckets[((ny / _HASH_SZ) | 0) * _HC + ((nx / _HASH_SZ) | 0)]) {
        _pushOutInto(nx, ny, _TANK_R);
        nx = _px; ny = _py;
        if (expect > 1.5 && (nx - x) * (nx - x) + (ny - y) * (ny - y) < expect * expect * 0.25) {
          wallStuckPen += 18;
        }
      }
      x = nx; y = ny;
    }
    prevT = t;

    if (avoidItems && t <= 12) {
      for (var ii = 0; ii < items.length; ii++) {
        var it = items[ii];
        if (it.type === 'shield' && self.powerLeft < 50) continue;
        var id2 = (x - it.x) * (x - it.x) + (y - it.y) * (y - it.y);
        if (id2 < 29.5 * 29.5) itemPen += 5000;
      }
    }

    for (var si = 0; si < _nSegs; si++) {
      var t0 = _segT0[si], t1 = _segT1[si];
      var wa = t - 0.9; if (wa < t0) wa = t0;
      var wb = t + 0.9; if (wb > t1) wb = t1;
      if (wa > wb) continue;

      var segDur = t1 - t0;
      var fa = segDur > 1e-6 ? (wa - t0) / segDur : 0;
      var fb = segDur > 1e-6 ? (wb - t0) / segDur : 1;
      var bx0 = _segX0[si], by0 = _segY0[si];
      var bdx = _segX1[si] - bx0, bdy = _segY1[si] - by0;
      var ax = bx0 + bdx * fa, ay = by0 + bdy * fa;
      var bx = bx0 + bdx * fb, by = by0 + bdy * fb;

      // Inlined _distSegPtSq(ax, ay, bx, by, x, y)
      var svx = bx - ax, svy = by - ay;
      var swx = x - ax, swy = y - ay;
      var c1 = swx * svx + swy * svy;
      var d2;
      if (c1 <= 0) {
        d2 = swx * swx + swy * swy;
      } else {
        var c2 = svx * svx + svy * svy;
        if (c2 <= c1) {
          var qdx = x - bx, qdy = y - by;
          d2 = qdx * qdx + qdy * qdy;
        } else {
          var pr = c1 / c2;
          var ex = x - (ax + pr * svx), ey = y - (ay + pr * svy);
          d2 = ex * ex + ey * ey;
        }
      }

      var hitR = _TANK_R + _segRad[si];
      var clr = Math.sqrt(d2) - hitR;

      if (_segPhantom[si]) {
        if (clr < minPhantomClr) minPhantomClr = clr;
      } else {
        if (clr < minRealClr) minRealClr = clr;
        if (clr <= 2.5 && t < firstHitT) firstHitT = t;
        if (clr < 28) {
          var urgency = t <= 8 ? 2.2 : (t <= 14 ? 1.4 : 0.8);
          weightedDanger += (28 - clr) * urgency;
        }
      }
    }
  }

  var startDist = Math.sqrt((self.x - goalX) * (self.x - goalX) + (self.y - goalY) * (self.y - goalY));
  var endDist = Math.sqrt((x - goalX) * (x - goalX) + (y - goalY) * (y - goalY));
  var progress = startDist - endDist;

  var score = 0;
  if (firstHitT < 999) {
    score -= 1000000 - firstHitT * 2000;
  } else if (minRealClr < 4.5) {
    score -= 200000 - minRealClr * 20000;
  }

  var cappedClr = minRealClr > 34 ? 34 : minRealClr;
  score += cappedClr * 120 - weightedDanger * 15;
  if (minPhantomClr < 14) score -= (14 - minPhantomClr) * 40;
  score += progress * 3.5;
  score -= wallStuckPen + itemPen;
  var endWallClr = _clearanceAt(x, y);
  if (endWallClr < 20) score -= (20 - endWallClr) * 6;
  return { score: score, minRealClr: minRealClr, minPhantomClr: minPhantomClr };
}

// ============================================================
// Aiming, Lead Prediction & 1-Bounce / Multi-Bounce Bank Shots
// ============================================================
function _predictEnemyInto(e, t) {
  var rec = _enemyHist[e.id];
  var vx = rec ? rec.vx : 0;
  var vy = rec ? rec.vy : 0;
  var scale = t <= 12 ? 1.0 : (t <= 24 ? 0.92 : 0.82);
  _pushOutInto(e.x + vx * t * scale, e.y + vy * t * scale, _TANK_R);
}

function _isShotSafe(ox, oy, selfId, svx, svy, fireAng, targetEnemy, isBig, isSpread) {
  var angles = isSpread ? [fireAng - 0.2, fireAng, fireAng + 0.2] : [fireAng];
  var brad = isBig ? 10 : 0;
  var pad = isBig ? 6 : 0;

  for (var ai = 0; ai < angles.length; ai++) {
    var ang = angles[ai];
    var dx = Math.cos(ang), dy = Math.sin(ang);
    var bx = ox, by = oy;
    var curT = 0;
    var bounced = false;
    var maxSimT = 40;

    for (var seg = 0; seg < 3 && curT < maxSimT; seg++) {
      var remDist = (maxSimT - curT) * _BULLET_SPD;
      _castRay(bx, by, dx, dy, remDist, pad);
      var hitDist = _rcT;
      var dt = hitDist / _BULLET_SPD;
      var nx = bx + dx * hitDist, ny = by + dy * hitDist;

      if (!bounced && targetEnemy) {
        var ed2 = _distSegPtSq(bx, by, nx, ny, targetEnemy.x, targetEnemy.y);
        if (ed2 <= (_TANK_R + brad - 2) * (_TANK_R + brad - 2)) {
          break;
        }
      }

      if (bounced) {
        var tMid = curT + dt * 0.5;
        var sxPred = ox + svx * Math.min(tMid, 12);
        var syPred = oy + svy * Math.min(tMid, 12);
        var sd2A = _distSegPtSq(bx, by, nx, ny, ox, oy);
        var sd2B = _distSegPtSq(bx, by, nx, ny, sxPred, syPred);
        var minD = Math.sqrt(sd2A < sd2B ? sd2A : sd2B);
        var dangerR = _TANK_R + brad + (curT < 16 ? 20 : 11);
        if (minD < dangerR) return false;
      }

      if (!_rcHit) break;
      if (_rcNx !== 0) dx = -dx;
      if (_rcNy !== 0) dy = -dy;
      bx = nx + _rcNx * 0.1;
      by = ny + _rcNy * 0.1;
      curT += dt;
      bounced = true;
    }
  }
  return true;
}

function _findBankShot1Bounce(ox, oy, selfId, svx, svy, enemy, isBig, isSpread) {
  var pad = isBig ? 8 : 0;
  var best = null;
  var maxRange = _BULLET_SPD * 65;

  function testMirror(rx, ry, isVert, minSpan, maxSpan) {
    var tx = enemy.x, ty = enemy.y;
    var ang = 0, totalDist = 0;
    for (var it = 0; it < 2; it++) {
      var mx = isVert ? (2 * rx - tx) : tx;
      var my = isVert ? ty : (2 * ry - ty);
      var mdx = mx - ox, mdy = my - oy;
      totalDist = Math.sqrt(mdx * mdx + mdy * mdy);
      if (totalDist > maxRange || totalDist < 35) return;

      var tFrac = isVert ? (Math.abs(mdx) > 1e-6 ? (rx - ox) / mdx : -1)
                         : (Math.abs(mdy) > 1e-6 ? (ry - oy) / mdy : -1);
      if (tFrac <= 0.03 || tFrac >= 0.97) return;

      var hx = ox + mdx * tFrac;
      var hy = oy + mdy * tFrac;
      var spanCoord = isVert ? hy : hx;
      if (spanCoord < minSpan + 5 || spanCoord > maxSpan - 5) return;

      ang = Math.atan2(mdy, mdx);
      _predictEnemyInto(enemy, totalDist / _BULLET_SPD);
      tx = _px; ty = _py;
    }

    var mxF = isVert ? (2 * rx - tx) : tx;
    var myF = isVert ? ty : (2 * ry - ty);
    var mdxF = mxF - ox, mdyF = myF - oy;
    totalDist = Math.sqrt(mdxF * mdxF + mdyF * mdyF);
    if (totalDist > maxRange) return;
    var tFracF = isVert ? (rx - ox) / mdxF : (ry - oy) / mdyF;
    if (tFracF <= 0.03 || tFracF >= 0.97) return;
    var hxF = ox + mdxF * tFracF, hyF = oy + mdyF * tFracF;
    var spanCoordF = isVert ? hyF : hxF;
    if (spanCoordF < minSpan + 5 || spanCoordF > maxSpan - 5) return;

    var leg1 = Math.sqrt((hxF - ox) * (hxF - ox) + (hyF - oy) * (hyF - oy));
    if (leg1 < 28) return;
    ang = Math.atan2(mdyF, mdxF);
    var ux = Math.cos(ang), uy = Math.sin(ang);
    _castRay(ox, oy, ux, uy, leg1 + 3, pad);
    if (!_rcHit || Math.abs(_rcT - leg1) > 4) return;
    if (isVert && _rcNx === 0) return;
    if (!isVert && _rcNy === 0) return;

    var rxOut = ox + ux * _rcT + _rcNx * 0.1;
    var ryOut = oy + uy * _rcT + _rcNy * 0.1;
    var ux2 = isVert ? -ux : ux;
    var uy2 = isVert ? uy : -uy;
    var leg2 = Math.sqrt((tx - rxOut) * (tx - rxOut) + (ty - ryOut) * (ty - ryOut));
    _castRay(rxOut, ryOut, ux2, uy2, leg2, pad);
    if (_rcHit) return;

    if (!_isShotSafe(ox, oy, selfId, svx, svy, ang, enemy, isBig, isSpread)) return;
    if (!best || totalDist < best.dist) {
      best = { ang: ang, dist: totalDist };
    }
  }

  testMirror(pad, 0, true, 0, _H);
  testMirror(_W - pad, 0, true, 0, _H);
  testMirror(0, pad, false, 0, _W);
  testMirror(0, _H - pad, false, 0, _W);

  for (var wi = 0; wi < _nWalls; wi++) {
    var x0 = _wx0[wi], y0 = _wy0[wi], x1 = _wx1[wi], y1 = _wy1[wi];
    if (ox < x0 - pad && enemy.x < x0 - pad) {
      if (Math.abs(ox - x0) + Math.abs(enemy.x - x0) <= maxRange) testMirror(x0 - pad, 0, true, y0, y1);
    }
    if (ox > x1 + pad && enemy.x > x1 + pad) {
      if (Math.abs(ox - x1) + Math.abs(enemy.x - x1) <= maxRange) testMirror(x1 + pad, 0, true, y0, y1);
    }
    if (oy < y0 - pad && enemy.y < y0 - pad) {
      if (Math.abs(oy - y0) + Math.abs(enemy.y - y0) <= maxRange) testMirror(0, y0 - pad, false, x0, x1);
    }
    if (oy > y1 + pad && enemy.y > y1 + pad) {
      if (Math.abs(oy - y1) + Math.abs(enemy.y - y1) <= maxRange) testMirror(0, y1 + pad, false, x0, x1);
    }
  }
  return best;
}

function _findBankShotMulti(ox, oy, selfId, svx, svy, enemy, isBig, isSpread) {
  var pad = isBig ? 8 : 0;
  var maxDist = _BULLET_SPD * 52;

  function probeAngle(ang) {
    var dx = Math.cos(ang), dy = Math.sin(ang);
    var bx = ox, by = oy, curDist = 0;
    var bounced = false;
    var bestMiss = 1e9, hitDist = 1e9;
    for (var seg = 0; seg < 4 && curDist < maxDist; seg++) {
      _castRay(bx, by, dx, dy, maxDist - curDist, pad);
      var nx = bx + dx * _rcT, ny = by + dy * _rcT;
      if (bounced) {
        _predictEnemyInto(enemy, (curDist + _rcT * 0.5) / _BULLET_SPD);
        var d2 = _distSegPtSq(bx, by, nx, ny, _px, _py);
        var d = Math.sqrt(d2);
        if (d < bestMiss) {
          bestMiss = d;
          hitDist = curDist + Math.sqrt((_px - bx) * (_px - bx) + (_py - by) * (_py - by));
        }
      }
      if (!_rcHit) break;
      if (_rcNx !== 0) dx = -dx;
      if (_rcNy !== 0) dy = -dy;
      bx = nx + _rcNx * 0.1;
      by = ny + _rcNy * 0.1;
      curDist += _rcT;
      bounced = true;
    }
    return { miss: bestMiss, dist: hitDist };
  }

  var nearAng = 0, nearMiss = 1e9;
  var baseAng = Math.atan2(enemy.y - oy, enemy.x - ox);
  for (var i = 0; i < 12; i++) {
    var a = baseAng + (i * Math.PI * 2) / 12;
    var res = probeAngle(a);
    if (res.miss < 45 && res.miss < nearMiss) {
      nearMiss = res.miss;
      nearAng = a;
    }
  }
  if (nearMiss < 45) {
    var step = 0.08, bestDist = 1e9;
    for (var ref = 0; ref < 2; ref++) {
      var candBestA = nearAng, candBestM = nearMiss;
      for (var k = -2; k <= 2; k++) {
        var ca = nearAng + k * step;
        var r2 = probeAngle(ca);
        if (r2.miss < candBestM) { candBestM = r2.miss; candBestA = ca; bestDist = r2.dist; }
      }
      nearAng = candBestA; nearMiss = candBestM;
      step *= 0.35;
    }
    if (nearMiss < 10 && _isShotSafe(ox, oy, selfId, svx, svy, nearAng, enemy, isBig, isSpread)) {
      return { ang: nearAng, dist: bestDist };
    }
  }
  return null;
}

// ============================================================
// Main Decision Entry Point
// ============================================================
function decide(state) {
  if (!state || !state.self) return { move: 0, turn: 0, aim: 0, fire: false };
  if (!_inited) _initMap(state);

  var tick = state.tick || 0;
  var self = state.self;
  var enemies = state.enemies || [];
  var bullets = state.bullets || [];
  var items = state.items || [];

  // 1. Calibrate fire-vs-aim rotation order on first fired shot
  if (_pendingShot && tick === _pendingShot.tick + 1) {
    for (var bi = 0; bi < bullets.length; bi++) {
      var b = bullets[bi];
      if (b.owner === self.id && b.life >= 98) {
        var bang = Math.atan2(b.vy, b.vx);
        var ePre = Math.abs(_wrap(bang - _pendingShot.preAim));
        var ePost = Math.abs(_wrap(bang - _pendingShot.postAim));
        if (Math.abs(ePre - ePost) > 0.015) {
          _fireAfterAim = ePost < ePre;
        }
        break;
      }
    }
    _pendingShot = null;
  }

  // 2. Update velocity memory & count active own bullets
  var selfHist = _enemyHist[-999];
  var svx = 0, svy = 0;
  if (selfHist && tick === selfHist.tick + 1) {
    svx = self.x - selfHist.x;
    svy = self.y - selfHist.y;
  }
  _enemyHist[-999] = { x: self.x, y: self.y, vx: svx, vy: svy, tick: tick };

  var ownBullets = 0;
  var ownCloseBounced = 0;
  for (var bi2 = 0; bi2 < bullets.length; bi2++) {
    var bl = bullets[bi2];
    if (bl.owner === self.id) {
      ownBullets++;
      if (bl.bounced) {
        var db2 = (bl.x - self.x) * (bl.x - self.x) + (bl.y - self.y) * (bl.y - self.y);
        if (db2 < 280 * 280) ownCloseBounced++;
      }
    }
  }

  var minEnemyGap = 1e9;
  for (var ei = 0; ei < enemies.length; ei++) {
    var e = enemies[ei];
    var prev = _enemyHist[e.id];
    if (prev && tick === prev.tick + 1) {
      var ivx = e.x - prev.x, ivy = e.y - prev.y;
      var dot = ivx * prev.vx + ivy * prev.vy;
      var vx = dot >= 0 ? (0.65 * ivx + 0.35 * prev.vx) : ivx;
      var vy = dot >= 0 ? (0.65 * ivy + 0.35 * prev.vy) : ivy;
      _enemyHist[e.id] = { x: e.x, y: e.y, vx: vx, vy: vy, heading: e.heading, aim: e.aim, tick: tick };
    } else {
      _enemyHist[e.id] = { x: e.x, y: e.y, vx: 0, vy: 0, heading: e.heading, aim: e.aim, tick: tick };
    }
  }

  var histSlot = _posHistIdx & 15;
  _posHistX[histSlot] = self.x;
  _posHistY[histSlot] = self.y;
  _posHistIdx++;
  if (_posHistCount < 16) _posHistCount++;

  var selfMaxSpd = (self.power === 'boost' && self.powerLeft > 0) ? 6 : 4;
  var sgx = _clamp((self.x / _NAV_SZ) | 0, 0, _NC - 1);
  var sgy = _clamp((self.y / _NAV_SZ) | 0, 0, _NR - 1);
  var selfCell = sgy * _NC + sgx;

  // 3. Stuck detection & recovery
  var forceReplan = false;
  if (_posHistCount >= 8 && _stuckTimer <= 0) {
    var oldSlot = (_posHistIdx - 8) & 15;
    var disp = Math.sqrt((self.x - _posHistX[oldSlot]) * (self.x - _posHistX[oldSlot]) +
                         (self.y - _posHistY[oldSlot]) * (self.y - _posHistY[oldSlot]));
    var cmdSum = 0;
    for (var hi = 1; hi <= 7; hi++) cmdSum += Math.abs(_posHistMove[(_posHistIdx - hi) & 15]);
    if (cmdSum > 3.5 && disp < 4.5) {
      _badCellUntil[selfCell] = tick + 45;
      var fgx = _clamp(((self.x + Math.cos(self.heading) * 30) / _NAV_SZ) | 0, 0, _NC - 1);
      var fgy = _clamp(((self.y + Math.sin(self.heading) * 30) / _NAV_SZ) | 0, 0, _NR - 1);
      _badCellUntil[fgy * _NC + fgx] = tick + 45;
      _stuckTimer = 10;
      var bestEscX = -Math.cos(self.heading), bestEscY = -Math.sin(self.heading), bestEscClr = -1;
      for (var ea = 0; ea < 8; ea++) {
        var ang = ea * Math.PI * 0.25;
        var c = _clearanceAt(self.x + Math.cos(ang) * 24, self.y + Math.sin(ang) * 24);
        if (c > bestEscClr) { bestEscClr = c; bestEscX = Math.cos(ang); bestEscY = Math.sin(ang); }
      }
      _stuckDirX = bestEscX; _stuckDirY = bestEscY;
      forceReplan = true;
    }
  }

  // 4. Update single-source Dijkstra on cell change / every 5 ticks / replan
  if (forceReplan || tick - _lastDijkstraTick >= 5 || selfCell !== _lastSelfCell) {
    _runDijkstra(self.x, self.y, tick, enemies, items, self.power, self.powerLeft);
    _lastDijkstraTick = tick;
    _lastSelfCell = selfCell;
  }

  // 5. Evaluate all enemies (maze distance + LOS)
  var primaryEnemy = null;
  var bestTargetScore = -1e12;
  var primaryGoalNode = -1;
  var primaryMazeDist = 1e12;
  var hasDirectLOS = new Uint8Array(enemies.length);
  var enemyDists = new Float64Array(enemies.length);

  for (var i = 0; i < enemies.length; i++) {
    var en = enemies[i];
    var ed = Math.sqrt((en.x - self.x) * (en.x - self.x) + (en.y - self.y) * (en.y - self.y));
    enemyDists[i] = ed;
    if (ed < minEnemyGap) minEnemyGap = ed;
    var los = _hasBulletLOS(self.x, self.y, en.x, en.y, 0);
    hasDirectLOS[i] = los ? 1 : 0;
    var g = _bestGoalNode(en.x, en.y, false);
    var md = g.totalDist < 1e11 ? g.totalDist : ed * 2.5;
    var sc = -md + (los ? 140 : 0) - (en.power === 'shield' ? 90 : 0);
    if (sc > bestTargetScore) {
      bestTargetScore = sc;
      primaryEnemy = en;
      primaryGoalNode = g.node;
      primaryMazeDist = md;
    }
  }

  // 6. Decide strategic movement destination
  var goalX = self.x, goalY = self.y;
  var goalNode = -1;

  var bestItem = null, bestItemScore = -1e12, bestItemNode = -1;
  var hasStrongPower = (self.power === 'shield' && self.powerLeft > 25) ||
                       ((self.power === 'big' || self.power === 'spread' || self.power === 'rapid') && self.powerLeft >= 2);
  var immediateThreat = false;
  for (var k = 0; k < enemies.length; k++) {
    if (enemyDists[k] < 170 && hasDirectLOS[k]) { immediateThreat = true; break; }
  }

  if (items.length > 0 && !(self.power === 'shield' && self.powerLeft > 30)) {
    for (var ii = 0; ii < items.length; ii++) {
      var it = items[ii];
      if (hasStrongPower && it.type === 'boost') continue;
      if ((self.power === 'big' || self.power === 'spread') && self.powerLeft >= 2 && it.type !== 'shield') continue;
      var ig = _bestGoalNode(it.x, it.y, true);
      if (ig.totalDist >= 1e11) continue;
      var val = it.type === 'shield' ? 360 : (it.type === 'big' ? 260 : (it.type === 'spread' ? 240 : (it.type === 'rapid' ? 210 : 120)));
      var isc = val - ig.totalDist;
      for (var ej = 0; ej < enemies.length; ej++) {
        var de = Math.sqrt((enemies[ej].x - it.x) * (enemies[ej].x - it.x) + (enemies[ej].y - it.y) * (enemies[ej].y - it.y));
        if (de < ig.totalDist - 80) isc -= 260;
      }
      if (isc > bestItemScore) { bestItemScore = isc; bestItem = it; bestItemNode = ig.node; }
    }
  }

  if (bestItem && (!primaryEnemy || (!immediateThreat && bestItemScore > -primaryMazeDist + 40))) {
    goalX = bestItem.x;
    goalY = bestItem.y;
    goalNode = bestItemNode;
  } else if (primaryEnemy) {
    var pIdx = enemies.indexOf(primaryEnemy);
    var pDist = enemyDists[pIdx];
    var pLos = hasDirectLOS[pIdx] === 1;

    if (!pLos) {
      goalX = primaryEnemy.x;
      goalY = primaryEnemy.y;
      goalNode = primaryGoalNode;

      if (primaryMazeDist < 560) {
        var bestVNode = -1;
        var bestVDist = primaryMazeDist;
        var vgx0 = _clamp(sgx - 8, 0, _NC - 1), vgx1 = _clamp(sgx + 8, 0, _NC - 1);
        var vgy0 = _clamp(sgy - 8, 0, _NR - 1), vgy1 = _clamp(sgy + 8, 0, _NR - 1);
        for (var minR = 115; minR >= 80 && bestVNode < 0; minR -= 35) {
          var minR2 = minR * minR;
          for (var vy = vgy0; vy <= vgy1; vy++) {
            var vrow = vy * _NC;
            for (var vx = vgx0; vx <= vgx1; vx++) {
              var vni = vrow + vx;
              if (!_walkable[vni] || _distArr[vni] >= bestVDist || _nodeClr[vni] < 17.0) continue;
              var vdx = _nodeX[vni] - primaryEnemy.x, vdy = _nodeY[vni] - primaryEnemy.y;
              var vd2 = vdx * vdx + vdy * vdy;
              if (vd2 < minR2 || vd2 > 540 * 540) continue;
              if (_hasBulletLOS(_nodeX[vni], _nodeY[vni], primaryEnemy.x, primaryEnemy.y, 0)) {
                bestVDist = _distArr[vni];
                bestVNode = vni;
              }
            }
          }
        }
        if (bestVNode >= 0) {
          goalX = _nodeX[bestVNode];
          goalY = _nodeY[bestVNode];
          goalNode = bestVNode;
        }
      }
    } else {
      var angFromEn = Math.atan2(self.y - primaryEnemy.y, self.x - primaryEnemy.x);
      var desiredRange = 250;
      if (self.power === 'shield' || self.power === 'spread' || self.power === 'big' || self.power === 'rapid') {
        desiredRange = 170;
      } else if (enemies.length === 1 && tick > 300) {
        desiredRange = Math.max(165, 250 - (tick - 300) * 0.12);
      }
      if (enemies.length === 1 && _clearanceAt(primaryEnemy.x, primaryEnemy.y) < 32) {
        desiredRange = Math.min(desiredRange, 175);
      }
      if (enemies.length >= 2) desiredRange = 310;

      var strafeSign = ((tick >> 5) & 1) === 0 ? 1 : -1;
      var perpA = angFromEn + strafeSign * 1.35;
      var perpB = angFromEn - strafeSign * 1.35;
      var clrA = _clearanceAt(self.x + Math.cos(perpA) * 55, self.y + Math.sin(perpA) * 55);
      var clrB = _clearanceAt(self.x + Math.cos(perpB) * 55, self.y + Math.sin(perpB) * 55);
      var useAng = clrA >= clrB - 2 ? perpA : perpB;

      var radial = 0;
      if (pDist > desiredRange + 60) radial = -0.6;
      else if (pDist < desiredRange - 50) radial = 0.7;

      var moveAng = Math.atan2(
        Math.sin(useAng) + radial * Math.sin(angFromEn),
        Math.cos(useAng) + radial * Math.cos(angFromEn)
      );
      goalX = _clamp(self.x + Math.cos(moveAng) * 110, 24, _W - 24);
      goalY = _clamp(self.y + Math.sin(moveAng) * 110, 24, _H - 24);
      if (!_segmentClear(self.x, self.y, goalX, goalY, 16.5, true)) {
        goalX = primaryEnemy.x;
        goalY = primaryEnemy.y;
        goalNode = primaryGoalNode;
      }
    }
  }

  // 7. Compute desired steering toward smoothed waypoint
  var wpX = goalX, wpY = goalY;
  if (goalNode >= 0) {
    var wp = _getSmoothedWaypoint(self.x, self.y, goalNode, goalX, goalY);
    wpX = wp[0]; wpY = wp[1];
  }

  if (_stuckTimer > 0) {
    _stuckTimer--;
    wpX = _clamp(self.x + _stuckDirX * 80, 22, _W - 22);
    wpY = _clamp(self.y + _stuckDirY * 80, 22, _H - 22);
  }

  var navDx = wpX - self.x, navDy = wpY - self.y;
  var navDist = Math.sqrt(navDx * navDx + navDy * navDy);
  var navMove = 0, navTurn = 0;

  if (navDist > 3) {
    var targetAng = Math.atan2(navDy, navDx);
    var fwdErr = _wrap(targetAng - self.heading);
    var revErr = _wrap(targetAng + Math.PI - self.heading);

    if (_revMode) {
      if (Math.abs(fwdErr) + 0.25 < Math.abs(revErr)) _revMode = false;
    } else {
      if (Math.abs(revErr) + 0.25 < Math.abs(fwdErr)) _revMode = true;
    }

    if (_revMode) {
      navTurn = _clamp(revErr / 0.17, -1, 1);
      var aErr = Math.abs(revErr);
      navMove = aErr < 0.75 ? -1 : (aErr < 1.25 ? -0.45 : -0.1);
    } else {
      navTurn = _clamp(fwdErr / 0.17, -1, 1);
      var aErr2 = Math.abs(fwdErr);
      navMove = aErr2 < 0.75 ? 1 : (aErr2 < 1.25 ? 0.45 : 0.1);
    }

    if (Math.abs(navMove) > 0.3) {
      var probeX = self.x + Math.cos(targetAng) * 22;
      var probeY = self.y + Math.sin(targetAng) * 22;
      if (!_isClear(probeX, probeY, 17.5)) {
        var leftAng = targetAng - 0.55, rightAng = targetAng + 0.55;
        var cL = _clearanceAt(self.x + Math.cos(leftAng) * 24, self.y + Math.sin(leftAng) * 24);
        var cR = _clearanceAt(self.x + Math.cos(rightAng) * 24, self.y + Math.sin(rightAng) * 24);
        var nudged = cL >= cR ? leftAng : rightAng;
        var nErr = _wrap((_revMode ? nudged + Math.PI : nudged) - self.heading);
        navTurn = _clamp(nErr / 0.17, -1, 1);
      }
    }
  }

  // 8. Bullet Threat Simulation & Rollout Dodging
  _buildThreatSegments(self, enemies, bullets, selfMaxSpd);
  var finalMove = navMove, finalTurn = navTurn;

  if (_nSegs > 0) {
    var avoidItems = (self.power === 'shield' && self.powerLeft > 20);
    var navEval = _evalRollout(self, navMove, navTurn, selfMaxSpd, wpX, wpY, items, avoidItems);
    if (navEval.minRealClr < 23 || navEval.minPhantomClr < 9) {
      var bestMove = navMove, bestTurn = navTurn, bestScore = navEval.score;
      var candMoves = [1, 1, 1, 1, 1, -1, -1, -1, 0];
      var candTurns = [-1, -0.5, 0, 0.5, 1, -1, 0, 1, 0];
      for (var ci = 0; ci < candMoves.length; ci++) {
        var res = _evalRollout(self, candMoves[ci], candTurns[ci], selfMaxSpd, wpX, wpY, items, avoidItems);
        if (res.score > bestScore) {
          bestScore = res.score;
          bestMove = candMoves[ci];
          bestTurn = candTurns[ci];
        }
      }
      finalMove = bestMove;
      finalTurn = bestTurn;
    }
  }

  _posHistMove[(_posHistIdx - 1) & 15] = finalMove;

  // Post-move tank origin for this tick's fire step
  var nextH = _wrap(self.heading + _clamp(finalTurn, -1, 1) * 0.17);
  _pushOutInto(
    self.x + Math.cos(nextH) * _clamp(finalMove, -1, 1) * selfMaxSpd,
    self.y + Math.sin(nextH) * _clamp(finalMove, -1, 1) * selfMaxSpd,
    _TANK_R
  );
  var fireOx = _px, fireOy = _py;

  // 9. Aiming & Shooting from exact post-move origin
  var isBig = self.power === 'big' && self.powerLeft > 0;
  var isSpread = self.power === 'spread' && self.powerLeft > 0;
  var bulletPad = isBig ? 8 : 0;
  var tankCollisionNear = minEnemyGap < 40;

  var desiredAim = self.aim;
  var fire = false;
  var bestShot = null;

  var allowBank = (ownCloseBounced === 0 && ownBullets < 2 && self.cooldown <= 3);
  var closestIdx1 = -1, closestIdx2 = -1, cd1 = 1e12, cd2 = 1e12;
  for (var si0 = 0; si0 < enemies.length; si0++) {
    if (enemyDists[si0] < cd1) { cd2 = cd1; closestIdx2 = closestIdx1; cd1 = enemyDists[si0]; closestIdx1 = si0; }
    else if (enemyDists[si0] < cd2) { cd2 = enemyDists[si0]; closestIdx2 = si0; }
  }

  for (var si = 0; si < enemies.length; si++) {
    var se = enemies[si];
    var dist = enemyDists[si];

    var tx = se.x, ty = se.y;
    for (var iter = 0; iter < 3; iter++) {
      var dLead = Math.sqrt((tx - fireOx) * (tx - fireOx) + (ty - fireOy) * (ty - fireOy));
      _predictEnemyInto(se, dLead / _BULLET_SPD);
      tx = _px; ty = _py;
    }
    var leadDist = Math.sqrt((tx - fireOx) * (tx - fireOx) + (ty - fireOy) * (ty - fireOy));
    var leadAng = Math.atan2(ty - fireOy, tx - fireOx);
    var directOk = _hasBulletLOS(fireOx, fireOy, tx, ty, bulletPad);

    if (!directOk) {
      var curDistF = Math.sqrt((se.x - fireOx) * (se.x - fireOx) + (se.y - fireOy) * (se.y - fireOy));
      if (_hasBulletLOS(fireOx, fireOy, se.x, se.y, bulletPad)) {
        tx = se.x; ty = se.y;
        leadDist = curDistF;
        leadAng = Math.atan2(ty - fireOy, tx - fireOx);
        directOk = true;
      }
    }

    if (directOk &&
        _isShotSafe(fireOx, fireOy, self.id, svx, svy, leadAng, se, isBig, isSpread) &&
        (!tankCollisionNear || _isShotSafe(self.x, self.y, self.id, svx, svy, leadAng, se, isBig, isSpread))) {
      var turnPenalty = Math.abs(_wrap(leadAng - self.aim)) * 120;
      var scDirect = 2000 - leadDist - turnPenalty + (se.power === 'shield' ? -80 : 0);
      if (!bestShot || scDirect > bestShot.score) {
        bestShot = { ang: leadAng, dist: leadDist, enemy: se, score: scDirect, kind: 0 };
      }
    } else if (allowBank && (si === closestIdx1 || si === closestIdx2) && (!bestShot || bestShot.kind > 0)) {
      var b1 = _findBankShot1Bounce(fireOx, fireOy, self.id, svx, svy, se, isBig, isSpread);
      if (b1 && (!tankCollisionNear || _isShotSafe(self.x, self.y, self.id, svx, svy, b1.ang, se, isBig, isSpread))) {
        var angDirE = Math.atan2(se.y - fireOy, se.x - fireOx);
        if (dist >= 135 || Math.abs(_wrap(b1.ang - angDirE)) < 0.45) {
          var scB1 = 900 - b1.dist * 0.6 - Math.abs(_wrap(b1.ang - self.aim)) * 90;
          if (!bestShot || scB1 > bestShot.score) {
            bestShot = { ang: b1.ang, dist: b1.dist, enemy: se, score: scB1, kind: 1 };
          }
        }
      }
    }
  }

  if (!bestShot && primaryEnemy && allowBank && self.cooldown <= 2 && enemyDists[enemies.indexOf(primaryEnemy)] >= 135) {
    var bMulti = _findBankShotMulti(fireOx, fireOy, self.id, svx, svy, primaryEnemy, isBig, isSpread);
    if (bMulti && (!tankCollisionNear || _isShotSafe(self.x, self.y, self.id, svx, svy, bMulti.ang, primaryEnemy, isBig, isSpread))) {
      bestShot = { ang: bMulti.ang, dist: bMulti.dist, enemy: primaryEnemy, score: 400 - bMulti.dist * 0.4, kind: 2 };
    }
  }

  if (bestShot) {
    desiredAim = bestShot.ang;
    if (self.cooldown <= 0) {
      var aimErr = Math.abs(_wrap(desiredAim - self.aim));
      var bigBonus = isBig ? 8 : 0;
      var spreadBonus = isSpread ? 0.06 : 0;
      var safeTol = Math.min(0.14, Math.atan2(11 + bigBonus, Math.max(45, bestShot.dist))) + spreadBonus;
      if (bestShot.kind > 0) safeTol = Math.min(safeTol, 0.035);

      var readyToFire = false;
      if (_fireAfterAim === true) {
        readyToFire = aimErr <= 0.25;
      } else if (_fireAfterAim === false) {
        readyToFire = aimErr <= safeTol;
      } else {
        readyToFire = aimErr <= Math.min(safeTol, 0.09) &&
                      _isShotSafe(fireOx, fireOy, self.id, svx, svy, self.aim, bestShot.enemy, isBig, isSpread);
        if (readyToFire && aimErr > 0.015) {
          var nextAimEst = _wrap(self.aim + _clamp(_wrap(desiredAim - self.aim), -0.25, 0.25));
          _pendingShot = { tick: tick, preAim: self.aim, postAim: nextAimEst };
        }
      }
      fire = readyToFire;
    }
  } else if (closestIdx1 >= 0 && cd1 < 340) {
    desiredAim = Math.atan2(enemies[closestIdx1].y - fireOy, enemies[closestIdx1].x - fireOx);
  } else if (navDist > 12) {
    desiredAim = Math.atan2(navDy, navDx);
  }

  var outMove = Number.isFinite(finalMove) ? _clamp(finalMove, -1, 1) : 0;
  var outTurn = Number.isFinite(finalTurn) ? _clamp(finalTurn, -1, 1) : 0;
  var outAim = Number.isFinite(desiredAim) ? _wrap(desiredAim) : self.aim;
  return {
    move: outMove,
    turn: outTurn,
    aim: outAim,
    fire: !!fire
  };
}
