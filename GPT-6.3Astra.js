// @name Codex · 折光
// 每局独立记忆。所有速度均以一帧为单位。
const prism = (() => {
  const PI=Math.PI, cos=Math.cos, sin=Math.sin, angle=Math.atan2;
  const clip=(x,a=-1,b=1)=>Math.max(a,Math.min(b,x));
  const wrap=a=>a-2*PI*Math.floor((a+PI)/(2*PI));
  const sq=x=>x*x, dist=(a,b)=>Math.sqrt(sq(a.x-b.x)+sq(a.y-b.y));
  let W,H,boxes,cols,rows,blocked,parent,depth,queue,route,tracks,focus;
  let last,stuck,rescue,reverse,side,until,nextPlan,goal;

  function init(s){
    W=s.width; H=s.height;
    boxes=s.walls.map(([x,y,w,h])=>[x,y,x+w,y+h]);
    tracks=new Map(); focus=null; last=null; stuck=rescue=nextPlan=until=0;
    side=s.self.y>H/2?-1:1; route=[]; goal=null;
    // 10 像素网格，外圈作哨兵。墙体按车身半径膨胀。
    cols=Math.floor((W-40)/10)+3; rows=Math.floor((H-40)/10)+3;
    const n=cols*rows;
    blocked=new Uint8Array(n); parent=new Int32Array(n);
    depth=new Int32Array(n); queue=new Int32Array(n);
    blocked.fill(1,0,cols); blocked.fill(1,n-cols);
    for(let j=1;j<rows-1;j++) blocked[j*cols]=blocked[j*cols+cols-1]=1;
    for(const [x,y,u,v] of boxes){
      const l=Math.max(1,Math.ceil((x-27)/10)), r=Math.min(cols-2,Math.floor((u+7)/10));
      for(let j=Math.max(1,Math.ceil((y-27)/10));j<=Math.min(rows-2,Math.floor((v+7)/10));j++)
        if(l<=r) blocked.fill(1,j*cols+l,j*cols+r+1);
    }
  }
  function point(i){return {x:10+10*(i%cols),y:10+10*Math.floor(i/cols)}}
  // 射线与扩张矩形相交。返回首次接触时间和反射轴。
  function cast(x,y,dx,dy,limit,r){
    let t=limit,axis=0;
    if(dx){const a=((dx>0?W-r:r)-x)/dx;if(a>=0&&a<t){t=a;axis=1}}
    if(dy){const a=((dy>0?H-r:r)-y)/dy;if(a>=0&&a<t){t=a;axis=2}}
    const ix=dx?1/dx:1e15,iy=dy?1/dy:1e15;
    for(let i=0;i<boxes.length;i++){
      const b=boxes[i];
      let a=(b[0]-r-x)*ix,c=(b[2]+r-x)*ix;
      if(a>c){const z=a;a=c;c=z}
      if(a>=t||c<0)continue;
      let d=(b[1]-r-y)*iy,f=(b[3]+r-y)*iy;
      if(d>f){const z=d;d=f;f=z}
      if(d>=t||f<0||a>f||d>c)continue;
      const k=Math.max(a,d);
      if(k< -1e-6)continue;
      t=Math.max(0,k);axis=a>d?1:2;
    }
    return [t,axis];
  }
  function clear(p,q,r){return !cast(p.x,p.y,q.x-p.x,q.y-p.y,1,r)[1]}
  function free(x,y,r,list){
    if(x<r||x>W-r||y<r||y>H-r)return false;
    for(let i=0;i<list.length;i++){
      const b=list[i],dx=Math.max(b[0]-x,0,x-b[2]),dy=Math.max(b[1]-y,0,y-b[3]);
      if(dx*dx+dy*dy<r*r)return false;
    }
    return true;
  }
  // 靠墙时从真实圆形车身位置接入网格，避免把墙另一侧当成起点。
  function access(p){
    let best=0,cost=Infinity;
    const x=clip(Math.round(p.x/10)-1,1,cols-2),y=clip(Math.round(p.y/10)-1,1,rows-2);
    for(let j=Math.max(1,y-3);j<=Math.min(rows-2,y+3);j++)
      for(let k=Math.max(1,x-3);k<=Math.min(cols-2,x+3);k++){
        const i=j*cols+k;
        if(blocked[i])continue;
        const q=point(i),d=dist(p,q);
        if(d>=cost)continue;
        if(d>9&&!clear(p,q,10))continue;
        best=i; cost=d;
      }
    return best;
  }
  function plan(s){
    const me=s.self,start=access(me); route=[];goal=null;nextPlan=s.tick+11;
    if(!start)return;
    parent.fill(0);parent[start]=-1;depth[start]=0;queue[0]=start;
    const dirs=[1,-1,cols,-cols];
    let end=1;
    for(let k=0;k<end;k++){
      const u=queue[k];
      for(let j=0;j<4;j++){
        const v=u+dirs[j];
        if(!blocked[v]&&!parent[v]){
          parent[v]=u;depth[v]=depth[u]+10;queue[end++]=v;
        }
      }
    }
    let best=Infinity,dest=0;
    for(const e of s.enemies){
      const i=access(e);if(!i||!parent[i])continue;
      const cost=depth[i]+dist(me,e)*.15-(e.id===focus?55:0)+(e.power==='shield'?110:0);
      if(cost<best){best=cost;goal=e;dest=i}
    }
    if(goal)focus=goal.id;
    let pick=0;
    for(const item of s.items){
      if(me.power==='shield'&&me.powerLeft>30)continue;
      const i=access(item);if(!i||!parent[i])continue;
      const value=({shield:590,spread:330,big:300,rapid:300,boost:210})[item.type]||100;
      const score=value-depth[i]-Math.max(0,260-best)-(me.power?85:0);
      if(score>pick){pick=score;dest=i;goal=item}
    }
    if(dest){
      route.push(goal);
      for(let i=dest;i!==start;i=parent[i])route.push(point(i));
      route.push(point(start));
    }
  }
  function waypoint(s,e){
    const m=s.self;
    if(s.tick>=nextPlan||!route.length||!s.enemies.some(o=>o.id===focus)||
      (goal&&goal.type&&!s.items.some(i=>i.x===goal.x&&i.y===goal.y)))plan(s);
    if(!route.length)return e;
    if(!goal.type)route[0]=s.enemies.find(o=>o.id===focus)||e;
    while(route.length>1&&dist(m,route[route.length-1])<8)route.pop();
    for(let i=Math.max(0,route.length-32);i<route.length-1;i++){
      if(clear(m,route[i],18)){route.length=i+1;break}
    }
    return route[route.length-1];
  }
  function lead(m,e,d){
    const v=tracks.get(e.id),t=Math.min(22,Math.max(0,(d-19)/19));
    let k=t*(t>13 ? 0.78:.96);
    while(k>.5&&!free(e.x+v.x*k,e.y+v.y*k,16,boxes))k*=.5;
    return {x:e.x+v.x*k,y:e.y+v.y*k};
  }
  // 用镜像点寻找一次反弹的路径，检查实际撞点与反射后的整段。
  function bank(m,e,r,max){
    let best=null;
    function test(axis,line,lo,hi){
      const a=axis===1?m.x:m.y,b=axis===1?e.x:e.y;
      if((a-line)*(b-line)<=0||Math.abs(a-line)<27)return;
      let p=lead(m,e,Math.hypot(2*line-a-b,axis===1?m.y-e.y:m.x-e.x));
      const dx=axis===1?2*line-p.x-m.x:p.x-m.x,dy=axis===2?2*line-p.y-m.y:p.y-m.y;
      const t=(line-a)/(axis===1?dx:dy),cross=axis===1?m.y+t*dy:m.x+t*dx;
      if(t<=0||t>=1||cross<lo+2||cross>hi-2)return;
      const len=Math.sqrt(dx*dx+dy*dy);
      if(len>=max)return;
      const hit=cast(m.x,m.y,dx,dy,1,r);
      if(hit[1]!==axis||Math.abs(hit[0]-t)>.0001)return;
      const q={x:m.x+dx*t,y:m.y+dy*t};
      q.x+=(p.x-q.x)*.0001;q.y+=(p.y-q.y)*.0001;
      if(!clear(q,p,r))return;
      max=len;best={a:angle(dy,dx),d:len};
    }
    test(1,r,0,H);test(1,W-r,0,H);test(2,r,0,W);test(2,H-r,0,W);
    for(const b of boxes){
      if(b[0]-m.x>max||m.x-b[2]>max||b[1]-m.y>max||m.y-b[3]>max)continue;
      test(1,m.x<b[0]?b[0]-r:b[2]+r,b[1],b[3]);
      test(2,m.y<b[1]?b[1]-r:b[3]+r,b[0],b[2]);
    }
    return best;
  }
  // 把未来弹道分到每帧，保留在车身可达范围内的线段。
  function hazards(s,speed){
    const m=s.self,frames=Array.from({length:14},()=>[]);
    let danger=false;
    for(const b of s.bullets){
      let {x,y,vx,vy}=b,active=b.owner!==m.id||b.bounced;
      const r=b.radius||0,end=Math.min(14,b.life);
      if(dist(m,b)>(speed+Math.hypot(vx,vy))*end+45)continue;
      let t=0;
      for(let bounce=0;bounce<7&&t<end;bounce++){
        const [dt,axis]=cast(x,y,vx,vy,end-t,r),stop=t+dt;
        if(active)for(let u=t;u<stop;){
          const j=Math.floor(u),v=Math.min(j+1,stop),px=x+vx*(u-t)-m.x,py=y+vy*(u-t)-m.y;
          if(px*px+py*py<sq(62+r+speed*v)){
            frames[j].push([px,py,vx,vy,u-j,v-u,18+r+Math.min(3,bounce)]);
            danger=true;
          }
          u=v;
        }
        if(!axis)break;
        x+=vx*dt;y+=vy*dt;t=stop;
        if(axis===1)vx=-vx;else vy=-vy;
        x+=vx*.00001;y+=vy*.00001;active=true;
      }
    }
    return danger?frames:null;
  }
  function steer(m,a){
    let delta=wrap(a-m.heading),move=1;
    if(Math.abs(delta)>PI/2){move=-1;delta=wrap(delta+PI)}
    return {move:Math.abs(delta)>1.05?0:move,turn:clip(delta/.17)};
  }
  function dodge(s,base,speed,frames){
    const m=s.self,near=boxes.filter(b=>b[0]<m.x+105&&b[2]>m.x-105&&b[1]<m.y+105&&b[3]>m.y-105);
    let best=Infinity,chosen=base;
    function run(move,turn,n){
      let h=m.heading,x=0,y=0,cost=.4*Math.abs(move-base.move)+.18*Math.abs(turn-base.turn);
      for(let j=0;j<14;j++){
        if(j<n)h+=.17*turn;
        let dx=move*speed*cos(h),dy=move*speed*sin(h);
        if(!free(m.x+x+dx,m.y+y+dy,16,near)){
          if(free(m.x+x+dx,m.y+y,16,near))dy=0;
          else if(free(m.x+x,m.y+y+dy,16,near))dx=0;
          else dx=dy=0;
          cost+=.14;
        }
        for(const e of s.enemies)if(sq(m.x+x+dx-e.x)+sq(m.y+y+dy-e.y)<1024){dx=dy=0;break}
        for(const p of frames[j]){
          const ax=p[0]-x-dx*p[4],ay=p[1]-y-dy*p[4],ux=p[2]-dx,uy=p[3]-dy;
          const k=clip(-(ax*ux+ay*uy)/(ux*ux+uy*uy||1),0,p[5]);
          const gap=Math.sqrt(sq(ax+k*ux)+sq(ay+k*uy))-p[6];
          if(gap<12)cost+=((gap<0?2500-30*gap:0)+.19*sq(12-gap))/(1+.18*j);
        }
        if(cost>=best)return;
        x+=dx;y+=dy;
      }
      best=cost;chosen={move,turn};
    }
    run(base.move,base.turn,3);
    if(best>0){
      for(const v of [-1,1]){
        run(v,0,0);
        for(const t of [-1,1])for(const n of [3,7,13])run(v,t,n);
      }
      run(0,base.turn,4);
    }
    return chosen;
  }
  return function(s){
    const m=s.self;
    if(!tracks||s.tick===0)init(s);
    if(!s.enemies.length)return {move:0,turn:0,aim:m.aim,fire:false};
    let enemy,score=Infinity,visible=false,d,r=m.power==='big'?10:0;
    for(const e of s.enemies){
      const old=tracks.get(e.id);
      tracks.set(e.id,{px:e.x,py:e.y,x:old ? 0.72*(e.x-old.px)+.28*old.x:0,y:old ? 0.72*(e.y-old.py)+.28*old.y:0});
      const len=dist(m,e),open=clear(m,e,r);
      const value=len+(open?0:1700)+(e.id===focus?0:35)+(e.power==='shield'?50:0)+
        22*Math.abs(wrap(angle(e.y-m.y,e.x-m.x)-m.aim));
      if(value<score){score=value;enemy=e;visible=open;d=len}
    }
    const way=waypoint(s,enemy);
    if(!visible){
      enemy=s.enemies.find(o=>o.id===focus)||enemy;d=dist(m,enemy);
    }
    let p=lead(m,enemy,d),shot=clear(m,p,r);
    if(!shot&&visible){p=enemy;shot=true}
    let aim=angle(p.y-m.y,p.x-m.x),range=dist(m,p);
    if(!shot&&d<480){
      const b=bank(m,enemy,r,Math.min(600,d+270));
      if(b){aim=b.a;range=b.d;shot=true}
    }
    const speed=m.power==='boost'?6:4;
    if(last&&Math.abs(last.move)>.6&&dist(m,last)<.65)stuck++;else stuck=0;
    if(stuck>=5){reverse=-last.move;rescue=8;stuck=0;side=-side;nextPlan=0}
    let dir=angle(way.y-m.y,way.x-m.x);
    if(visible&&d<355&&(!goal||!goal.type||d<145)){
      const bearing=angle(enemy.y-m.y,enemy.x-m.x);
      const shield=m.power==='shield',ideal=shield?42:enemy.power==='shield'?255:143;
      const offset=clip(1.57+(ideal-d)*.006,shield ? 0.1:.52,2.53);
      if(s.tick>=until){side=-side;until=s.tick+24+Math.floor(Math.random()*23)}
      const ok=a=>clear(m,{x:m.x+cos(a)*44,y:m.y+sin(a)*44},17);
      if(!ok(bearing+side*offset)&&ok(bearing-side*offset)){side=-side;until=s.tick+19}
      if(ok(bearing+side*offset))dir=bearing+side*offset;
      else if(d<ideal&&ok(bearing+PI))dir=bearing+PI;
    }
    let base=steer(m,dir);
    if(rescue>0){rescue--;base={move:reverse,turn:side}}
    const threats=hazards(s,speed);
    const action=threats?dodge(s,base,speed,threats):base;
    // 兼顾先转炮塔与先开火两种帧内顺序。
    const error=Math.abs(wrap(aim-m.aim));
    const tolerance=Math.min(.54,.25+(r+9)/Math.max(30,range));
    let fire=!!(shot&&m.cooldown<=0&&range<1450&&error<tolerance);
    if(fire&&m.power==='spread'&&d>70){
      for(const a of [aim-.2,aim+.2])if(cast(m.x,m.y,cos(a),sin(a),35,0)[1])fire=false;
    }
    last={x:m.x,y:m.y,move:action.move};
    return {move:action.move,turn:action.turn,aim,fire};
  };
})();
function decide(state){return prism(state)}
