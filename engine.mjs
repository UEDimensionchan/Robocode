export const W = 1200, H = 720, R = 16, HZ = 20;
export const LIMIT = 90 * HZ;
export const MODES = {normal:'普通赛', items:'道具赛'};
export const PALETTE = ['#ff615b', '#49df9b', '#549cff', '#ffb744', '#b38aff', '#38d7ec', '#ff78bd', '#e0d8ad'];
// Thin maze walls: 8 px thick, centered on the given line.
const T = 8;
const h = (x1,x2,y) => [x1-T/2, y-T/2, x2-x1+T, T];
const v = (x,y1,y2) => [x-T/2, y1-T/2, T, y2-y1+T];
const edgeH = (x1,x2,y) => { const w=h(x1,x2,y); w[0]=Math.max(0,w[0]); w[2]=Math.min(W,x2+T/2)-w[0]; return w; };
const edgeV = (x,y1,y2) => { const w=v(x,y1,y2); w[1]=Math.max(0,w[1]); w[3]=Math.min(H,y2+T/2)-w[1]; return w; };
const SPAWNS = [[60,60],[1140,660],[1140,60],[60,660],[540,180],[660,540],[300,420],[900,300]];
export const MAPS = [
  {name:'回廊迷阵', walls:[
    edgeV(240,0,240), h(120,360,360), v(360,360,600), edgeV(240,480,720),
    h(480,720,120), v(480,120,240), h(480,840,480), v(720,240,480),
    edgeV(600,600,720), edgeV(960,0,180), h(840,1080,240), v(840,240,360),
    v(960,360,600), edgeH(1080,1200,480), h(120,240,240)
  ], spawns:SPAWNS},
  {name:'对称仓房', walls:[
    h(120,420,180), v(420,180,300), v(240,360,600), edgeV(840,0,120), h(600,840,120),
    h(780,1080,540), v(780,420,540), v(960,120,360), edgeV(360,600,720), h(360,600,600),
    v(600,240,480), h(480,720,360)
  ], spawns:[[60,60],[1140,660],[1140,60],[60,660],[540,60],[660,660],[60,360],[1140,360]]},
  {name:'碎格战场', walls:[
    h(180,300,240), v(480,180,300), h(660,780,240), v(960,180,300),
    v(240,420,540), h(420,540,480), v(720,420,540), h(900,1020,480),
    edgeV(600,0,120), edgeV(600,600,720), edgeH(0,120,360), edgeH(1080,1200,360)
  ], spawns:SPAWNS},
];

const clamp = (n,lo,hi) => Math.max(lo,Math.min(hi,n));
const angle = a => Math.atan2(Math.sin(a),Math.cos(a));
const intersects = (x,y,[a,b,w,h]) => {
  const dx = x-clamp(x,a,a+w), dy = y-clamp(y,b,b+h);
  return dx*dx+dy*dy < R*R;
};

export function readMap(m) {
  const inside = ([x,y]) => x>=R && y>=R && x<=W-R && y<=H-R;
  const tuple = (v,n) => Array.isArray(v) && v.length===n && v.every(Number.isFinite);
  if (!m || typeof m.name !== 'string' || !m.name.trim() || m.name.length>28 ||
      !Array.isArray(m.walls) || m.walls.length>96 || !Array.isArray(m.spawns) ||
      m.spawns.length<2 || m.spawns.length>8) throw Error('地图需包含名称、最多 96 段墙和 2–8 个出生点。');
  for (const wall of m.walls) {
    if (!tuple(wall,4)) throw Error('墙必须使用 [x,y,宽,高]。');
    const [x,y,w,h] = wall;
    if (x<0 || y<0 || w<8 || h<8 || x+w>W || y+h>H) throw Error('墙必须位于场地内，宽高至少为 8。');
  }
  for (const [i,p] of m.spawns.entries()) {
    if (!tuple(p,2) || !inside(p) || m.walls.some(w => intersects(...p,w)) ||
        m.spawns.slice(0,i).some(q => Math.hypot(p[0]-q[0],p[1]-q[1]) < 2*R)) throw Error('出生点必须位于场内，并避开墙和其他出生点。');
  }
  return {name:m.name.trim(), walls:m.walls, spawns:m.spawns};
}

export function rng(seed) {
  let s = seed>>>0;
  return () => {s=(Math.imul(s,1664525)+1013904223)>>>0; return s / 4294967296;};
}

// ---------- items ----------
// ammo: number of shots; ticks: duration in frames.
export const ITEMS = {
  spread: {label:'散射', mark:'散', ammo:3},
  rapid:  {label:'连发', mark:'连', ticks:6*HZ},
  shield: {label:'护盾', mark:'盾', ticks:10*HZ},
  big:    {label:'巨弹', mark:'巨', ammo:3},
  boost:  {label:'加速', mark:'速', ticks:6*HZ},
};
export const ITEM_TYPES = Object.keys(ITEMS);
export const ITEM_EVERY = 5*HZ, ITEM_MAX = 3, ITEM_R = 12;
const COOLDOWN = 12, RAPID_COOLDOWN = 4, SPEED = 4, BOOST_SPEED = 6, BULLET_SPEED = 19;
// Every bullet bounces off walls and the frame and expires after BULLET_LIFE frames.
export const BULLET_LIFE = 5*HZ, BIG_RADIUS = 10;

// ---------- random maze ----------
// Perfect maze (randomised depth-first search), then some extra walls knocked out so there
// are loops, then collinear pieces merged. Higher levels use smaller cells and keep more walls.
// level: [cell size, share of walls knocked out]
export const MAZE_LEVELS = [
  [240,0.3],[240,0.12],[120,0.45],[120,0.3],[120,0.18],[80,0.35],[80,0.25],[80,0.16],[80,0.1],
];
export function randomMaze(seed, level=0) {
  const random = rng((seed ^ 0x5bd1e995)>>>0);
  const lv = Math.max(0, Math.min(MAZE_LEVELS.length-1, level));
  const [C, knock] = MAZE_LEVELS[lv];
  const cols = W/C, rows = H/C;
  const hw = Array.from({length:rows+1}, () => Array(cols).fill(true)); // hw[r][c]: line y=r*C, cell column c
  const vw = Array.from({length:cols+1}, () => Array(rows).fill(true)); // vw[c][r]: line x=c*C, cell row r
  const seen = Array.from({length:rows}, () => Array(cols).fill(false));
  const stack = [[Math.floor(random()*cols), Math.floor(random()*rows)]];
  seen[stack[0][1]][stack[0][0]] = true;
  while (stack.length) {
    const [x,y] = stack[stack.length-1];
    const options = [[1,0],[-1,0],[0,1],[0,-1]].filter(([dx,dy]) => {
      const nx=x+dx, ny=y+dy; return nx>=0 && ny>=0 && nx<cols && ny<rows && !seen[ny][nx];
    });
    if (!options.length) { stack.pop(); continue; }
    const [dx,dy] = options[Math.floor(random()*options.length)];
    if (dx===1) vw[x+1][y]=false; else if (dx===-1) vw[x][y]=false;
    else if (dy===1) hw[y+1][x]=false; else hw[y][x]=false;
    seen[y+dy][x+dx] = true; stack.push([x+dx,y+dy]);
  }
  for (let r=1;r<rows;r++) for (let c=0;c<cols;c++) if (hw[r][c] && random()<knock) hw[r][c]=false;
  for (let c=1;c<cols;c++) for (let r=0;r<rows;r++) if (vw[c][r] && random()<knock) vw[c][r]=false;
  const walls = [];
  for (let r=1;r<rows;r++) for (let c=0;c<cols;) {
    if (!hw[r][c]) { c++; continue; }
    let e=c; while (e+1<cols && hw[r][e+1]) e++;
    walls.push(edgeH(c*C,(e+1)*C,r*C)); c=e+1;
  }
  for (let c=1;c<cols;c++) for (let r=0;r<rows;) {
    if (!vw[c][r]) { r++; continue; }
    let e=r; while (e+1<rows && vw[c][e+1]) e++;
    walls.push(edgeV(c*C,r*C,(e+1)*C)); r=e+1;
  }
  const cells = [];
  for (let r=0;r<rows;r++) for (let c=0;c<cols;c++) cells.push([c*C+C/2, r*C+C/2]);
  for (let i=cells.length-1;i>0;i--) { const j=Math.floor(random()*(i+1)); [cells[i],cells[j]]=[cells[j],cells[i]]; }
  const spawns = [];
  for (const gap of [360,280,200,120,0]) {
    for (const p of cells) {
      if (spawns.length>=8) break;
      if (!spawns.includes(p) && spawns.every(q => Math.hypot(p[0]-q[0],p[1]-q[1])>=gap)) spawns.push(p);
    }
    if (spawns.length>=8) break;
  }
  return {name:'随机迷宫 · 难度 '+(lv+1), walls, spawns, random:true, level:lv};
}

// ---------- collision helpers ----------
// Earliest entry time t∈[0,1] of a point moving by (dx,dy) into the box, and which axis it entered through.
function boxHit(x,y,dx,dy,wall,radius=0) {
  let enter = 0, exit = 1, axis = -1;
  // Clip in place to avoid creating temporary arrays per bullet and wall.
  for (let i=0; i<2; i++) {
    const p = i===0 ? x : y, d = i===0 ? dx : dy;
    const min = wall[i]-radius, max = min+wall[i+2]+2*radius;
    if (!d) { if(p<min || p>max) return null; continue; }
    const t1 = (min-p)/d, t2 = (max-p)/d, lo=Math.min(t1,t2);
    if (lo>enter) { enter=lo; axis=i; }
    exit = Math.min(exit,Math.max(t1,t2));
    if (enter>exit) return null;
  }
  return {t:enter, axis};
}
export function boxTime(x,y,dx,dy,wall) { const hit=boxHit(x,y,dx,dy,wall); return hit?hit.t:Infinity; }

function circleTime(x,y,dx,dy,tank,reach=R) {
  const ox=x-tank.x, oy=y-tank.y, a=dx*dx+dy*dy;
  const c=ox*ox+oy*oy-reach*reach, b=ox*dx+oy*dy, discriminant=b*b-a*c;
  if(c<=0) return 0;
  if(discriminant<0 || !a) return Infinity;
  const t=(-b-Math.sqrt(discriminant))/a;
  return t>=0&&t<=1?t:Infinity;
}

export function blocked(map,x,y) {
  return x<R || y<R || x>W-R || y>H-R || map.walls.some(w=>intersects(x,y,w));
}
const FRAME = [[-50,-50,W+100,50],[-50,H,W+100,50],[-50,-50,50,H+100],[W,-50,50,H+100]];

export function makeBattle(map,bots,seed,round,mode='normal') {
  if (!Object.hasOwn(MODES,mode)) throw Error('未知的比赛模式。');
  const random = rng(seed);
  const slots = [...map.spawns];
  for (let i=slots.length-1;i>0;i--) {
    const j=Math.floor(random()*(i+1));
    [slots[i],slots[j]]=[slots[j],slots[i]];
  }
  return {map, mode, solid:[...map.walls,...FRAME], tick:0, bullets:[], effects:[], items:[], winners:null,
    random: rng((seed ^ Math.imul(round+1,0x85ebca6b))>>>0), itemId: 0,
    tanks:bots.map((bot,i)=>{
      const [x,y]=slots[(i+round)%slots.length];
      const heading=Math.atan2(H/2-y,W/2-x);
      return {id:i,name:bot.name,color:bot.color,x,y,heading,
        get aim() { return this.heading; }, // Legacy scripts read the barrel direction.
        hp:100,cooldown:0,kills:0,fault:'',power:'',powerLeft:0};
    })};
}

export function observe(battle,tank) {
  const state = ({id,x,y,heading,aim,hp,cooldown,power,powerLeft}) => ({id,x,y,heading,aim,hp,cooldown,power,powerLeft});
  const {map,mode,tick,tanks,bullets,items}=battle;
  return {mode,tick, width:W,height:H,walls:map.walls,self:state(tank),
    enemies:tanks.filter(t=>t!==tank&&t.hp>0).map(state),
    bullets:bullets.map(({x,y,vx,vy,owner,life,bounced,radius})=>({x,y,vx,vy,owner,life,bounced,radius})),
    items:items.map(({x,y,type})=>({x,y,type}))};
}

function spawnItem(battle) {
  const {map,tanks,items,random}=battle;
  for (let attempt=0; attempt<40; attempt++) {
    const x=40+random()*(W-80), y=40+random()*(H-80);
    if (blocked(map,x,y)) continue;
    if (tanks.some(t=>t.hp>0 && Math.hypot(t.x-x,t.y-y)<90)) continue;
    if (items.some(i=>Math.hypot(i.x-x,i.y-y)<120)) continue;
    items.push({id:battle.itemId++, x, y, type:ITEM_TYPES[Math.floor(random()*ITEM_TYPES.length)], born:battle.tick});
    return;
  }
}

function updateItems(battle,survivors) {
  // A remaining tick covers the entire move/fire/collision step just completed.
  for (const tank of survivors) {
    if (ITEMS[tank.power]?.ticks && --tank.powerLeft<=0) {
      tank.power='';
      tank.powerLeft=0;
    }
  }
  if (battle.tick%ITEM_EVERY===0 && battle.items.length<ITEM_MAX) spawnItem(battle);
  if (!battle.items.length) return;
  battle.items=battle.items.filter(item=>{
    const tank=survivors.find(t=>Math.hypot(t.x-item.x,t.y-item.y)<R+ITEM_R);
    if (!tank) return true;
    const spec=ITEMS[item.type];
    tank.power=item.type;
    tank.powerLeft=spec.ammo||spec.ticks;
    battle.effects.push({x:item.x,y:item.y,tick:battle.tick,color:tank.color,pickup:true});
    return false;
  });
}

export function advance(battle,actions) {
  const {map,tanks,bullets,effects,solid}=battle;
  const alive = tanks.filter(t=>t.hp>0);
  const next = alive.map(t=>{
    const a=actions[t.id]||{};
    const turn = Number.isFinite(a.turn)?clamp(a.turn,-1,1):0;
    const throttle=Number.isFinite(a.move)?clamp(a.move,-1,1):0;
    if (turn) t.heading = angle(t.heading+turn*0.17);
    if (!throttle) return {x:t.x,y:t.y};
    const speed = t.power==='boost'?BOOST_SPEED:SPEED;
    const dx=Math.cos(t.heading)*throttle*speed,dy=Math.sin(t.heading)*throttle*speed;
    const x=blocked(map,t.x+dx,t.y)?t.x:t.x+dx;
    const y=blocked(map,x,t.y+dy)?t.y:t.y+dy;
    return {x,y};
  });
  const canMove = next.map((p,i)=>alive.every((t,j)=> i===j ||
    (Math.hypot(p.x-t.x,p.y-t.y)>=2*R && Math.hypot(p.x-next[j].x,p.y-next[j].y)>=2*R)));
  for(const [i,t] of alive.entries()){
    if(canMove[i]) Object.assign(t,next[i]);
    t.cooldown=Math.max(0,t.cooldown-1);
    if(actions[t.id]?.fire!==true || t.cooldown) continue;
    t.cooldown=t.power==='rapid'?RAPID_COOLDOWN:COOLDOWN;
    const shot = (a,radius) => bullets.push({x:t.x,y:t.y,vx:Math.cos(a)*BULLET_SPEED,vy:Math.sin(a)*BULLET_SPEED,
      owner:t.id,color:t.color,radius,bounced:false,life:BULLET_LIFE});
    if (t.power==='spread') { for (const off of [-0.2,0,0.2]) shot(t.heading+off,0); }
    else shot(t.heading, t.power==='big'?BIG_RADIUS:0);
    if (ITEMS[t.power]?.ammo && --t.powerLeft<=0) { t.power=''; t.powerLeft=0; }
  }
  battle.effects=effects.filter(e=>battle.tick-e.tick<(e.big?20:12));
  battle.bullets=bullets.filter(b=>{
    if (--b.life<=0) { battle.effects.push({x:b.x,y:b.y,tick:battle.tick,color:'#e7ead8'}); return false; }
    let remaining=1;
    for (let pass=0; pass<4 && remaining>0; pass++) {
      const dx=b.vx*remaining, dy=b.vy*remaining;
      let wall=null;
      const r=b.radius||0;
      for (const w of solid) {
        const hit=boxHit(b.x,b.y,dx,dy,w,r);
        if (hit && (!wall || hit.t<wall.t)) wall=hit;
      }
      let target=null, time=wall?wall.t:Infinity;
      for (const t of alive) {
        if (t.hp<=0 || (t.id===b.owner && !b.bounced)) continue;
        const hit=circleTime(b.x,b.y,dx,dy,t,R+r);
        if (hit<time) { time=hit; target=t; }
      }
      if (target) {
        const x=b.x+dx*time, y=b.y+dy*time;
        if (target.power==='shield') {
          target.power=''; target.powerLeft=0;
          battle.effects.push({x,y,tick:battle.tick,color:target.color});
        } else {
          target.hp=0;
          if (b.owner!==target.id) tanks[b.owner].kills++;
          battle.effects.push({x:target.x,y:target.y,tick:battle.tick,color:target.color,big:true});
        }
        return false;
      }
      if (!wall) { b.x+=dx; b.y+=dy; return true; }
      const x=b.x+dx*wall.t, y=b.y+dy*wall.t;
      // reflect off the face we entered through, nudge back out of the wall
      b.bounced=true; b.px=undefined;
      if (wall.axis===0 || wall.axis===-1) b.vx=-b.vx;
      if (wall.axis===1 || wall.axis===-1) b.vy=-b.vy;
      b.x=x+Math.sign(b.vx)*0.01; b.y=y+Math.sign(b.vy)*0.01;
      remaining*=1-wall.t;
    }
    return true;
  });
  battle.tick++;
  const survivors=alive.filter(t=>t.hp>0);
  if (battle.mode==='items') updateItems(battle,survivors);
  if(survivors.length<=1 || battle.tick>=LIMIT){
    // Only survivors score. An empty array ends the round with zero points.
    battle.winners=survivors.map(t=>t.id);
  }
}
