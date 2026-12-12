// @name 折线
const STEP = 20, R = 16, TAU = 2 * Math.PI;
const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
const wrap = a => a - TAU * Math.floor((a + Math.PI) / TAU);
const dist = (x, y) => Math.hypot(x, y);
let map, route = [], planned = -100, goalKey, last, stuck = 0, escape = 0;
const tracks = new Map();

// First contact of a moving point with an expanded wall, in units of velocity.
function hit(x, y, vx, vy, w, pad, limit) {
  const l = w[0]-pad, r = w[0]+w[2]+pad, t = w[1]-pad, b = w[1]+w[3]+pad;
  if ((!vx && (x<l || x>r)) || (!vy && (y<t || y>b))) return Infinity;
  const ax = vx ? (l-x)/vx : -Infinity, bx = vx ? (r-x)/vx : Infinity;
  const ay = vy ? (t-y)/vy : -Infinity, by = vy ? (b-y)/vy : Infinity;
  const start = Math.max(0, Math.min(ax,bx), Math.min(ay,by));
  return start <= limit && start <= Math.min(Math.max(ax,bx), Math.max(ay,by)) ? start : Infinity;
}
function clear(x,y,u,v,pad,walls) {
  for (const w of walls) if (hit(x,y,u-x,v-y,w,pad,1) !== Infinity) return false;
  return true;
}
function build(s) {
  const cols = Math.floor((s.width-R-1-STEP)/STEP)+1;
  const rows = Math.floor((s.height-R-1-STEP)/STEP)+1, n = cols*rows;
  const blocked = new Uint8Array(n), right = new Uint8Array(n), down = new Uint8Array(n);
  function mark(arr,l,t,r,b) {
    const c0 = Math.max(0,Math.ceil(l/STEP)-1), c1 = Math.min(cols-1,Math.floor(r/STEP)-1);
    const a = Math.max(0,Math.ceil(t/STEP)-1), z = Math.min(rows-1,Math.floor(b/STEP)-1);
    for(let j=a;j<=z;j++) for(let i=c0;i<=c1;i++) arr[j*cols+i]=1;
  }
  for(const w of s.walls) {
    const l=w[0]-16.1,t=w[1]-16.1,r=w[0]+w[2]+16.1,b=w[1]+w[3]+16.1;
    mark(blocked,l,t,r,b); mark(right,l-STEP,t,r,b); mark(down,l,t-STEP,r,b);
  }
  return {cols,rows,n,blocked,right,down,queue:new Int32Array(n),prev:new Int32Array(n)};
}
function point(i) {return {x:(i%map.cols+1)*STEP,y:(Math.floor(i/map.cols)+1)*STEP};}
function plan(s,g,range) {
  const {cols,rows,blocked,right,down,queue,prev}=map, a=s.self;
  const cx=Math.round(a.x/STEP)-1, cy=Math.round(a.y/STEP)-1;
  let start=-1,best=Infinity;
  for(let j=Math.max(0,cy-2);j<=Math.min(rows-1,cy+2);j++)
    for(let i=Math.max(0,cx-2);i<=Math.min(cols-1,cx+2);i++) {
      const k=j*cols+i,p=point(k),d=dist(p.x-a.x,p.y-a.y);
      if(!blocked[k] && d<best && clear(a.x,a.y,p.x,p.y,R,s.walls)) {start=k;best=d;}
    }
  route=[];
  if(start<0) return;
  prev.fill(-1); prev[start]=start; queue[0]=start;
  let head=0,tail=1,goal=start,score=Infinity,depth=0,nextLayer=1;
  function add(i,from) {if(prev[i]<0 && !blocked[i]) {prev[i]=from;queue[tail++]=i;}}
  while(head<tail) {
    if(head===nextLayer){depth++;nextLayer=tail;}
    const k=queue[head++], c=k%cols, p=point(k);
    const d=dist(p.x-g.x,p.y-g.y), cost=d+depth*1.6;
    if(cost<score){score=cost;goal=k;}
    if(d<range){goal=k;break;}
    if(c && !right[k-1]) add(k-1,k);
    if(c+1<cols && !right[k]) add(k+1,k);
    if(k>=cols && !down[k-cols]) add(k-cols,k);
    if(k+cols<map.n && !down[k]) add(k+cols,k);
  }
  for(let k=goal;k!==start;k=prev[k]) route.push(point(k));
  route.push(point(start));route.reverse();
}
// Trace the nearest rounds over a short horizon, including wall and border rebounds.
function threats(s) {
  const a=s.self, nearby=[];
  for(const b of s.bullets) {
    const d=dist(b.x-a.x,b.y-a.y);
    if(d<335 && b.life>0) nearby.push({b,d});
  }
  nearby.sort((u,v)=>u.d-v.d);
  const paths=[];
  for(const {b} of nearby.slice(0,12)) {
    let x=b.x,y=b.y,vx=b.vx,vy=b.vy,armed=b.owner!==a.id || b.bounced,time=0;
    const rad=b.radius||0,end=Math.min(14,b.life), parts=[];
    for(let bounce=0;bounce<5 && time<end;bounce++) {
      const tx=vx>0?(s.width-rad-x)/vx:vx<0?(rad-x)/vx:Infinity;
      const ty=vy>0?(s.height-rad-y)/vy:vy<0?(rad-y)/vy:Infinity;
      let dt=Math.min(tx,ty,end-time),flipX=tx<=ty,flipY=ty<=tx;
      for(const w of s.walls) {
        const h=hit(x,y,vx,vy,w,rad,dt);
        if(h===Infinity) continue;
        dt=h;
        const px=x+vx*h,py=y+vy*h;
        const dx=Math.min(Math.abs(px-w[0]+rad),Math.abs(px-w[0]-w[2]-rad));
        const dy=Math.min(Math.abs(py-w[1]+rad),Math.abs(py-w[1]-w[3]-rad));
        flipX=dx<=dy+1e-7;flipY=dy<=dx+1e-7;
      }
      dt=Math.max(0,dt);
      if(armed) parts.push({x,y,vx,vy,t:time,end:time+dt});
      x+=vx*dt;y+=vy*dt;time+=dt;
      if(flipX) vx=-vx;if(flipY) vy=-vy;
      x+=vx*.0001;y+=vy*.0001; armed=true;
    }
    if(parts.length) paths.push({parts,rad});
  }
  return paths;
}
function steer(a,angle) {
  let off=wrap(angle-a.heading), move=1;
  if(Math.abs(off)>Math.PI/2){off=wrap(off+Math.PI);move=-1;}
  return {move:move*clamp(1.35-Math.abs(off),0,1),turn:clamp(off/.17,-1,1)};
}
function evade(s,act,paths,speed) {
  if(!paths.length) return act;
  const a=s.self, walls=s.walls.filter(w=>a.x>w[0]-110 && a.x<w[0]+w[2]+110 && a.y>w[1]-110 && a.y<w[1]+w[3]+110);
  function risk(cmd) {
    let x=a.x,y=a.y,h=a.heading,peak=0,total=0;
    for(let t=0;t<14;t++) {
      h+=cmd.turn*.17;
      const u=clamp(x+speed*cmd.move*Math.cos(h),R,s.width-R);
      const v=clamp(y+speed*cmd.move*Math.sin(h),R,s.height-R);
      const ok=clear(x,y,u,v,R,walls),mx=ok?u-x:0,my=ok?v-y:0;
      for(const path of paths) for(const p of path.parts) {
        const lo=Math.max(0,p.t-t),hi=Math.min(1,p.end-t);
        if(lo>=hi) continue;
        const dx=p.x+p.vx*(t-p.t)-x,dy=p.y+p.vy*(t-p.t)-y;
        const vx=p.vx-mx,vy=p.vy-my;
        const f=clamp(-(dx*vx+dy*vy)/(vx*vx+vy*vy||1),lo,hi);
        const gap=dist(dx+f*vx,dy+f*vy)-R-path.rad;
        const danger=Math.max(0,10-gap)*(gap<=1?4:1)/(1+.045*t);
        peak=Math.max(peak,danger);total+=danger;
      }
      x+=mx;y+=my;
    }
    return peak+.035*total;
  }
  let best=risk(act),choice=act;
  if(best>0) for(const move of [1,-1,0]) for(const turn of (move?[0,1,-1]:[0])) {
    const cmd={move,turn},score=risk(cmd)+.12*Math.abs(move-act.move)+.08*Math.abs(turn-act.turn);
    if(score<best){best=score;choice=cmd;}
  }
  return choice;
}
function decide(s) {
  const a=s.self;
  if(!map) map=build(s);
  if(!s.enemies.length) return {move:0,turn:0,aim:a.aim,fire:false};
  let target,visible,best=Infinity;
  for(const e of s.enemies) {
    const prev=tracks.get(e.id), fresh=prev && prev.tick===s.tick-1;
    tracks.set(e.id,{
      x:e.x, y:e.y, tick:s.tick,
      vx:fresh ? 0.65*(e.x-prev.x)+0.35*prev.vx : 0,
      vy:fresh ? 0.65*(e.y-prev.y)+0.35*prev.vy : 0
    });
    const sight=clear(a.x,a.y,e.x,e.y,0,s.walls);
    const score=dist(e.x-a.x,e.y-a.y)-(sight?620:0)+(e.power==='shield'?95:0);
    if(score<best){best=score;target=e;visible=sight;}
  }
  const e=target,tr=tracks.get(e.id),d=dist(e.x-a.x,e.y-a.y),speed=a.power==='boost'?6:4;
  let lead=Math.max(0,(d-20)/19),px=e.x,py=e.y;
  for(let i=0;i<3;i++){px=e.x+tr.vx*lead;py=e.y+tr.vy*lead;lead=Math.max(0,(dist(px-a.x,py-a.y)-20)/19);}
  if(px<R || py<R || px>s.width-R || py>s.height-R || !clear(e.x,e.y,px,py,R,s.walls)){px=e.x;py=e.y;}
  const aim=Math.atan2(py-a.y,px-a.x),err=Math.abs(wrap(aim-a.aim));
  const fire=a.cooldown<=0 && err<Math.min(.24,Math.atan2(a.power==='big'?22:13,Math.max(1,d-20))) &&
    clear(a.x,a.y,px,py,a.power==='big'?10:0,s.walls);
  let goal=e,key=e.id,item=false;
  let itemCost=Infinity;
  for(const it of s.items) {
    if(a.power==='shield' || (a.power && it.type!=='shield')) continue;
    const cost=dist(it.x-a.x,it.y-a.y)-(it.type==='shield'?95:0);
    if(cost<itemCost && cost<Math.min(290,d*.6) && (!visible || d>230)){
      itemCost=cost;goal=it;key='item/'+it.x+'/'+it.y;item=true;
    }
  }
  let angle=Math.atan2(goal.y-a.y,goal.x-a.x);
  if(last && Math.abs(last.move)>.45 && dist(a.x-last.x,a.y-last.y)<.65) stuck++;
  else stuck=Math.max(0,stuck-2);
  if(stuck>=5){escape=7;stuck=0;planned=-100;}
  if(!item && visible && d<420) {
    const side=(Math.sin(a.heading-angle)>=0?1:-1);
    angle+=side*(d<115?2.1:d<260?1.35:.9);
    if(!clear(a.x,a.y,a.x+48*Math.cos(angle),a.y+48*Math.sin(angle),R,s.walls) ||
       a.x+48*Math.cos(angle)<R || a.y+48*Math.sin(angle)<R ||
       a.x+48*Math.cos(angle)>s.width-R || a.y+48*Math.sin(angle)>s.height-R)
      angle=2*Math.atan2(e.y-a.y,e.x-a.x)-angle;
    planned=-100;
  } else if(!clear(a.x,a.y,goal.x,goal.y,R+.1,s.walls)) {
    if(s.tick-planned>=22 || key!==goalKey || !route.length) {
      plan(s,goal,item?22:38);planned=s.tick;goalKey=key;
    }
    let i=Math.min(12,route.length-1);
    while(i>0 && !clear(a.x,a.y,route[i].x,route[i].y,R+.1,s.walls)) i--;
    if(i>0) route.splice(0,i);
    if(route.length) angle=Math.atan2(route[0].y-a.y,route[0].x-a.x);
  } else planned=-100;
  let cmd=steer(a,angle);
  if(escape>0){if(escape===7) last.back=last.move>0?-1:1;cmd={move:last.back,turn:.7};escape--;}
  cmd=evade(s,cmd,threats(s),speed);
  last={x:a.x,y:a.y,move:cmd.move,back:last?last.back:1};
  return {move:cmd.move,turn:cmd.turn,aim,fire};
}
