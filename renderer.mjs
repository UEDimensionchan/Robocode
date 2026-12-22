import {W,H,R,HZ,ITEMS,ITEM_R} from './engine.mjs';

export const ITEM_COLORS = {
  spread:'#ff9b71', rapid:'#ffcf4d', shield:'#5ad9ff', big:'#cf9bff', boost:'#50e4ae'
};
const canvas=document.getElementById('board'), c=canvas.getContext('2d',{alpha:false});
const PAD=22, FW=W+PAD*2, FH=H+PAD*2, TAU=Math.PI*2;
const INK='#e6edf6', PAPER='#10141b';
canvas.style.aspectRatio=FW+' / '+FH;
let scale=1, labelScale=1, fieldKey=null;
const background=document.createElement('canvas');

export function fit(){
  const dpr=Math.min(3,window.devicePixelRatio||1);
  const cssWidth=canvas.getBoundingClientRect().width;
  labelScale=Math.max(1,Math.min(2.4,780/cssWidth));
  const width=Math.max(780,Math.round(cssWidth*dpr));
  if(canvas.width===width && fieldKey)return;
  canvas.width=width;
  canvas.height=Math.round(width*FH/FW);
  scale=width/FW;
  fieldKey=null;
}

// Only the map and viewport change the cached battlefield.
function field(map){
  if(fieldKey===map)return background;
  background.width=canvas.width;
  background.height=canvas.height;
  const g=background.getContext('2d');
  g.fillStyle=PAPER;
  g.fillRect(0,0,background.width,background.height);
  g.setTransform(scale,0,0,scale,PAD*scale,PAD*scale);
  const floor=g.createRadialGradient(W/2,H/2,0,W/2,H/2,720);
  floor.addColorStop(0,'#222f3e');
  floor.addColorStop(1,'#19232f');
  g.fillStyle=floor;
  g.fillRect(0,0,W,H);
  g.lineWidth=1;
  g.strokeStyle='#a9caff12';
  g.beginPath();
  for(let x=40;x<W;x+=40){g.moveTo(x,0);g.lineTo(x,H);}
  for(let y=40;y<H;y+=40){g.moveTo(0,y);g.lineTo(W,y);}
  g.stroke();
  g.strokeStyle='#91a8c54d';
  g.lineWidth=1.4;
  g.beginPath();
  for(let y=120;y<H;y+=120){
    for(let x=120;x<W;x+=120){
      g.moveTo(x-4,y);g.lineTo(x+4,y);
      g.moveTo(x,y-4);g.lineTo(x,y+4);
    }
  }
  g.stroke();
  g.lineWidth=6;
  g.strokeStyle='#526171';
  g.strokeRect(-3,-3,W+6,H+6);
  g.fillStyle='#8290a2';
  for(let x=40;x<W;x+=40){
    const size=x%120===0?8:4;
    g.fillRect(x-1,-6-size,2,size);g.fillRect(x-1,H+6,2,size);
  }
  for(let y=40;y<H;y+=40){
    const size=y%120===0?8:4;
    g.fillRect(-6-size,y-1,size,2);g.fillRect(W+6,y-1,size,2);
  }
  g.strokeStyle='#ffcb48';
  g.lineWidth=5;
  for(const x of [-3,W+3])for(const y of [-3,H+3]){
    g.beginPath();
    g.moveTo(x+(x<0?28:-28),y);g.lineTo(x,y);g.lineTo(x,y+(y<0?28:-28));g.stroke();
  }
  g.fillStyle='#0a1019aa';
  for(const [x,y,w,h] of map.walls)g.fillRect(x-1,y+2,w+2,h+3);
  for(const [x,y,w,h] of map.walls){
    g.fillStyle='#8596ab';g.fillRect(x,y,w,h);
    g.fillStyle='#b3c1d0';g.fillRect(x,y,w,1.5);g.fillRect(x,y,1.5,h);
    g.fillStyle='#5d7087';g.fillRect(x,y+h-1.5,w,1.5);g.fillRect(x+w-1.5,y,1.5,h);
    for(let i=4;i<Math.max(w,h);i+=120){
      if(w>h)g.fillRect(x+i-1,y+2,2,h-4);
      else g.fillRect(x+2,y+i-1,w-4,2);
    }
  }
  fieldKey=map;
  return background;
}

function pill(x,y,w,h,r){
  c.beginPath();
  if(c.roundRect)c.roundRect(x,y,w,h,r);
  else c.rect(x,y,w,h);
}
const turnTo=(a,b)=>Math.atan2(Math.sin(b-a),Math.cos(b-a));
function view(t,alpha){
  if(t.px===undefined||alpha>=1)return t;
  return {...t,x:t.px+(t.x-t.px)*alpha,y:t.py+(t.y-t.py)*alpha,
    heading:t.ph+turnTo(t.ph,t.heading)*alpha};
}

function drawTank(t,tick){
  const {x,y,color}=t;
  const paint=tankPaint(color);
  if(t.power==='shield'&&(t.powerLeft>=40||Math.floor(tick/3)%2===0)){
    c.strokeStyle=ITEM_COLORS.shield;c.lineWidth=3;
    c.beginPath();c.arc(x,y,R+8,0,TAU);c.stroke();
  }
  c.save();
  c.translate(x,y);
  c.rotate(t.heading);
  if(t.power==='boost'){
    c.fillStyle=ITEM_COLORS.boost;
    c.fillRect(-24,-11,8,3);c.fillRect(-24,8,8,3);
  }
  c.fillStyle=paint.outline;pill(-17,-17,34,34,5);c.fill();
  for(const track of [-15,8]){
    c.fillStyle=paint.detail;pill(-15,track,30,7,2);c.fill();
    c.fillStyle=color;
    for(let i=-14;i<15;i+=5)c.fillRect(i,track+1,3.5,5);
  }
  c.fillStyle=color;pill(-13,-10,26,20,3);c.fill();
  c.strokeStyle=paint.detail;c.lineWidth=1.5;c.stroke();
  c.fillStyle=paint.detail;
  for(let i=-6;i<=6;i+=4)c.fillRect(-11,i,3,2);
  // The barrel, chassis and tracks share the same transform, including in replays.
  c.fillStyle=paint.outline;
  pill(4,-4.5,22,9,2);c.fill();
  c.fillStyle=paint.barrel;c.fillRect(4,-2.5,20,5);
  c.fillStyle=color;c.fillRect(21,-3.5,4,7);
  if(t.power==='big'){c.beginPath();c.arc(24,0,5,0,TAU);c.fill();}
  c.beginPath();c.arc(0,0,7.5,0,TAU);c.fillStyle=paint.turret;c.fill();
  c.strokeStyle=paint.detail;c.lineWidth=2;c.stroke();
  c.fillStyle=color;c.beginPath();c.arc(0,0,4,0,TAU);c.fill();
  c.restore();

  c.font='bold 17px "Segoe UI","Microsoft YaHei UI",sans-serif';
  c.textAlign='center';c.textBaseline='middle';
  const tw=Math.min(c.measureText(t.name).width,240/Math.sqrt(labelScale));
  const spacing=23+12*labelScale;
  const below=y<spacing+(t.power?32:12)*labelScale;
  const ly=below?y+spacing:y-spacing;
  const half=Math.max(tw/2+9,t.power?42:0)*labelScale;
  const lx=Math.min(W-half,Math.max(half,x));
  c.save();
  c.translate(lx,ly);
  c.scale(labelScale,labelScale);
  c.fillStyle='#0d121bee';pill(-tw/2-8,-12,tw+16,24,5);c.fill();
  c.fillStyle=paint.label;c.fillText(t.name,0,0,tw);
  if(t.power){
    const spec=ITEMS[t.power], tag=spec.label+(spec.ammo?' ×'+t.powerLeft:' '+Math.ceil(t.powerLeft/HZ)+'s');
    c.font='600 14px "Segoe UI","Microsoft YaHei UI",sans-serif';
    const py=below?22:-22;
    c.lineWidth=4;c.strokeStyle=PAPER;c.strokeText(tag,0,py);
    c.fillStyle=ITEM_COLORS[t.power];c.fillText(tag,0,py);
  }
  c.restore();
}
function drawItem(item,tick){
  c.save();
  c.translate(item.x,item.y);
  const size=Math.min(1.8,labelScale);
  c.scale(size,size);
  const r=ITEM_R+1, color=ITEM_COLORS[item.type];
  c.fillStyle=color;c.beginPath();c.arc(0,0,r,0,TAU);c.fill();
  c.strokeStyle=color;c.globalAlpha=.55;c.lineWidth=2;
  c.beginPath();c.arc(0,0,r+5+Math.sin((tick-item.born)/4)*2,0,TAU);c.stroke();c.globalAlpha=1;
  c.fillStyle=PAPER;c.font='700 15px "Microsoft YaHei UI","Segoe UI",sans-serif';
  c.textAlign='center';c.textBaseline='middle';c.fillText(ITEMS[item.type].mark,0,0);
  c.restore();
}
function drawWreck(t){
  c.save();c.translate(t.x,t.y);c.rotate(t.heading);
  c.fillStyle='#394353';pill(-14,-14,28,28,3);c.fill();
  c.strokeStyle='#69798a';c.lineWidth=2.5;c.beginPath();
  c.moveTo(-6,-6);c.lineTo(6,6);c.moveTo(6,-6);c.lineTo(-6,6);c.stroke();
  c.restore();
}
function shade(hex,amount){
  const n=parseInt(hex.slice(1,7),16), f=v=>Math.round(amount<0?v*(1+amount):v+(255-v)*amount);
  return '#'+[n>>16,n>>8&255,n&255].map(v=>f(v).toString(16).padStart(2,'0')).join('');
}
// Cache derived colors across frames. Dark hulls and shots keep their original fill.
const paintCache=new Map();
function tankPaint(color){
  const cached=paintCache.get(color);
  if(cached)return cached;
  const rgb=parseInt(color.slice(1),16);
  const luma=.299*(rgb>>16)+.587*(rgb>>8&255)+.114*(rgb&255);
  const dark=luma<115;
  const highlight=dark ? shade(color,.72) : null;
  const paint={
    outline:dark ? shade(color,.58) : '#0b1018',
    detail:shade(color,dark ? .22 : -.52),
    barrel:shade(color,.35),
    turret:shade(color,dark ? .48 : .3),
    label:highlight ?? shade(color,.23),
    winner:highlight ?? shade(color,.25),
    shot:highlight ?? shade(color,-.28),
    bigShot:highlight ?? '#111',
    shotWidth:dark ? 1.6 : .8,
  };
  if(paintCache.size>=64)paintCache.clear();
  paintCache.set(color,paint);
  return paint;
}
export function drawBattle(v,{alpha,preview,replayLabel,result,hint}){
  const {map:m,tanks,bullets,effects,tick,items}=v;
  c.setTransform(1,0,0,1,0,0);
  c.drawImage(field(m),0,0);
  c.setTransform(scale,0,0,scale,PAD*scale,PAD*scale);
  if(preview){
    c.strokeStyle='#72869d';c.setLineDash([4,5]);c.lineWidth=1.5;
    for(const [x,y] of m.spawns){c.beginPath();c.arc(x,y,20,0,TAU);c.stroke();}
    c.setLineDash([]);
  }
  for(const item of items)drawItem(item,tick);
  for(const t of tanks)if(!t.hp)drawWreck(t);
  for(const b of bullets){
    const bx=b.px===undefined?b.x:b.px+(b.x-b.px)*alpha, by=b.px===undefined?b.y:b.py+(b.y-b.py)*alpha;
    if(b.life<20)c.globalAlpha=Math.max(.25,b.life/20);
    c.beginPath();c.arc(bx,by,b.radius?b.radius:4.5,0,TAU);
    const paint=tankPaint(b.color);
    c.fillStyle=b.color;c.fill();
    c.strokeStyle=b.radius?paint.bigShot:paint.shot;
    c.lineWidth=b.radius?2:paint.shotWidth;
    c.stroke();
    c.globalAlpha=1;
  }
  for(const t of tanks)if(t.hp)drawTank(view(t,alpha),tick);
  for(const e of effects){
    const life=e.big?20:12, age=tick-e.tick, k=age/life;
    c.globalAlpha=Math.max(0,1-k);
    if(e.big){
      c.fillStyle=e.color;
      for(let i=0;i<10;i++){const a=i*TAU/10+e.x, d=6+age*3.2;c.beginPath();c.arc(e.x+Math.cos(a)*d,e.y+Math.sin(a)*d,4*(1-k)+1,0,TAU);c.fill();}
      c.strokeStyle=e.color;c.lineWidth=3;c.beginPath();c.arc(e.x,e.y,8+age*2.6,0,TAU);c.stroke();
    } else {
      c.strokeStyle=e.color==='#e7ead8'?'#a7b5c4':e.color;c.lineWidth=e.pickup?3:2;
      c.beginPath();c.arc(e.x,e.y,(e.pickup?10:3)+age*(e.pickup?2.4:1.6),0,TAU);c.stroke();
    }
    c.globalAlpha=1;
  }
  if(v.winners){
    const color=v.winners.length===1?tankPaint(tanks[v.winners[0]].color).winner:INK;
    c.save();
    c.translate(W/2,H/2);
    c.scale(labelScale,labelScale);
    const width=W/labelScale;
    c.fillStyle='#0d121bf0';c.fillRect(-width/2,-51,width,102);
    c.textAlign='center';c.textBaseline='middle';
    c.font='700 32px "Segoe UI","Microsoft YaHei UI",sans-serif';c.fillStyle=color;
    c.fillText(result,0,-12,width-40);
    c.font='600 17px Consolas,"Microsoft YaHei UI",monospace';c.fillStyle='#bdc9da';
    c.fillText(hint,0,23,width-40);
    c.restore();
  }
  if(replayLabel){
    c.save();
    c.scale(labelScale,labelScale);
    c.font='700 15px Consolas,"Microsoft YaHei UI",monospace';c.textAlign='left';c.textBaseline='middle';
    const tag='▶ 回放 · '+replayLabel;
    c.fillStyle=INK;pill(10,10,c.measureText(tag).width+20,26,5);c.fill();
    c.fillStyle=PAPER;c.fillText(tag,20,23);
    c.restore();
  }
}
