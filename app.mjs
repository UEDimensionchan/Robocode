import {MAPS,W,H,R,HZ,LIMIT,PALETTE,ITEMS,ITEM_R,readMap,randomMaze,makeBattle,observe,advance} from './engine.mjs';
import {vmReady,makeBrain,MAX_SOURCE,EXAMPLES} from './bots.mjs';

const $=id=>document.getElementById(id);
const el=(tag,text,klass)=>{
  const x=document.createElement(tag);
  if(text!==undefined) x.textContent=text;
  if(klass) x.className=klass;
  return x;
};
const backup=(key,data)=>{try{localStorage.setItem(key,JSON.stringify(data));}catch{/* file browser may disable storage */}};
const restore=(key,fallback)=>{try{return JSON.parse(localStorage.getItem(key))??fallback;}catch{return fallback;}};
let bots=restore('circuit-bots-v1',EXAMPLES.map(b=>({...b})));
let maps=[...MAPS,...restore('circuit-maps-v1',[])];
let quickjs,battle,match=null,paused=false,replay=null;
let brains=[],history=[],scores=[],runtimeFaults=new Map(),importBusy=false,generation=0;

const chosen=()=>bots.filter(b=>b.enabled).map((b,i)=>({...b,color:PALETTE[i]}));
const RANDOM='random';
const randomInfo={name:'随机迷宫',random:true,spawns:Array(8).fill([0,0])};
const map=()=>$('map').value===RANDOM?randomInfo:maps[Number($('map').value)||0];
const mazeSeed=(seed,round)=>(Math.imul(seed>>>0,31)+Math.imul(round+1,0x9e3779b9))>>>0;
const roundMap=(seed,round)=>map().random?randomMaze(mazeSeed(seed,round),round):map();
const roundLabel=()=>'第 '+(match.index+1)+(Number.isFinite(match.total)?' / '+match.total:'')+' 局';
function tell(text,error=false){
  $('message').textContent=text;
  $('message').classList.toggle('error',error);
}
function renderMaps(selected=RANDOM){
  $('map').replaceChildren(new Option('随机迷宫（每局不同）',RANDOM),...maps.map((m,i)=>new Option(m.name,String(i))));
  $('map').value=String(selected);
}
function updateControls(){
  const active=!!match, count=chosen().length, busy=!!match&&!match.waiting;
  $('start').disabled=importBusy||!quickjs||count<2||count>map().spawns.length;
  $('start').firstChild.textContent=active?'重新开始 ':'开始比赛 ';
  $('start').title=active?'结束当前比赛并从第 1 局重新开始':'';
  for(const id of ['map','rounds','seed','mapImport','demo']) $(id).disabled=active||importBusy;
  $('import').disabled=active||importBusy||!quickjs;
  $('next').hidden=!(match&&match.waiting);
  $('replay').disabled=busy||!(replay?.done||history.some(e=>e.frames));
  $('replay').textContent=replay?.done?'↺ 重播':'↺ 回放本局';
  $('pause').disabled=!(busy||(replay&&!replay.done));
  $('stop').disabled=!(active||replay);
  $('stop').textContent=replay?'退出回放':'停止';
  $('pause').textContent=paused?'继续':'暂停';
}
const SVG_NS='http://www.w3.org/2000/svg';
function tankIcon(color){
  const svg=document.createElementNS(SVG_NS,'svg');
  svg.setAttribute('viewBox','0 0 16 20');svg.setAttribute('class','tank-icon');svg.setAttribute('aria-hidden','true');
  svg.style.color=color;
  svg.innerHTML='<rect x="1" y="7" width="3.5" height="12" rx="1" fill="currentColor" opacity=".55"/>'+
    '<rect x="11.5" y="7" width="3.5" height="12" rx="1" fill="currentColor" opacity=".55"/>'+
    '<rect x="3" y="8" width="10" height="10" rx="1.5" fill="currentColor"/>'+
    '<rect x="6.75" y="1" width="2.5" height="9" rx=".8" fill="currentColor"/>'+
    '<circle cx="8" cy="13" r="3" fill="#0b110c" opacity=".35"/>'+
    '<circle cx="8" cy="13" r="2" fill="currentColor"/>';
  return svg;
}
const NAME_MAX=28;
let editing=null;
function nameProblem(name,except){
  if(!name)return '名称不能为空';
  if(name.length>NAME_MAX)return '名称最多 '+NAME_MAX+' 个字符';
  if(bots.some(b=>b!==except&&b.name===name))return '已有同名机器人「'+name+'」';
  return '';
}
function startRename(b){
  if(match||importBusy)return;
  editing=b;roster();
  const input=$('roster').querySelector('.rename-input');
  input?.focus();input?.select();
}
function commitRename(b,value){
  if(editing!==b)return;
  editing=null;
  const name=value.trim(), old=b.name;
  if(name===old){roster();return;}
  const problem=nameProblem(name,b);
  if(problem){roster();tell('改名失败：'+problem,true);return;}
  b.name=name;backup('circuit-bots-v1',bots);
  if(history.length){
    for(const s of scores)if(s.key===b.key)s.name=name;
    roster();scoreTable(scores);
  } else preview();
  tell('已将「'+old+'」改名为「'+name+'」。');
}
function roster(){
  const enabled=chosen(), locked=!!match||importBusy;
  $('count').textContent=enabled.length+' 台已选 · 地图容纳 '+map().spawns.length+' 台';
  $('roster').replaceChildren(...bots.map((b,i)=>{
    const row=el('div',undefined,'bot'+(b.enabled?'':' off')), check=el('input');
    check.type='checkbox';check.id='bot-'+i;check.checked=b.enabled;check.disabled=locked;
    check.onchange=()=>{b.enabled=check.checked;backup('circuit-bots-v1',bots);preview();};
    const color=enabled.find(e=>e.key===b.key)?.color??'#5a6656';
    const dot=tankIcon(color);
    let label;
    if(editing===b){
      label=el('input',undefined,'rename-input');
      label.value=b.name;label.maxLength=NAME_MAX;label.setAttribute('aria-label','新名称');
      label.onkeydown=e=>{
        if(e.key==='Enter'){e.preventDefault();commitRename(b,label.value);}
        else if(e.key==='Escape'){editing=null;roster();}
      };
      label.onblur=()=>commitRename(b,label.value);
    } else {
      label=el('label',undefined,'bot-name');label.htmlFor=check.id;label.title=b.name+'（双击改名）';
      label.append(b.name);
      if(b.key.startsWith('demo-'))label.append(el('small','示例'));
      label.ondblclick=e=>{e.preventDefault();startRename(b);};
    }
    const rename=el('button','✎','icon-btn');rename.type='button';
    rename.disabled=locked||editing===b;rename.title='改名';rename.setAttribute('aria-label','重命名 '+b.name);
    rename.onclick=()=>startRename(b);
    const remove=el('button','×','icon-btn remove');remove.type='button';
    remove.disabled=locked;remove.title='移除';remove.setAttribute('aria-label','移除 '+b.name);
    remove.onclick=()=>{bots=bots.filter(v=>v!==b);backup('circuit-bots-v1',bots);preview();};
    row.append(check,dot,label,rename,remove);
    return row;
  }));
}
function scoreTable(entries) {
  const sorted=[...entries].sort((a,b)=>b.points-a.points||b.wins-a.wins||b.kills-a.kills);
  const top=sorted[0]?.points||0;
  $('scores').replaceChildren(...sorted.map((s,i)=>{
    const row=el('tr',undefined,top&&s.points===top?'lead':''), name=el('td'), label=el('div',undefined,'name'),dot=tankIcon(s.color);
    label.append(dot,el('span',s.name));name.append(label);
    const rank=el('td');rank.append(el('span',String(i+1),'rank'));
    row.append(rank,name,el('td',s.wins),el('td',s.kills),el('td',s.points));
    return row;
  }));
}
const withScore=b=>({...b,wins:0,kills:0,points:0});
function preview(){
  roster();updateControls();
  const selected=chosen();
  replay=null;paused=false;
  battle=makeBattle(roundMap(Number($('seed').value)||0,0),selected.slice(0,map().spawns.length),Number($('seed').value)||0,0);
  scoreTable(selected.map(withScore));
  $('stageState').textContent='待命';
  $('roundText').textContent=selected.length>map().spawns.length?'请减少参赛机器人':'准备就绪';
  history=[];$('results').hidden=true;
  paint();
}

function formatTime(tick){
  const seconds=tick/HZ;
  return String(Math.floor(seconds/60)).padStart(2,'0')+':'+(seconds%60).toFixed(1).padStart(4,'0');
}
const canvas=$('board'), c=canvas.getContext('2d');
const TAU=Math.PI*2;
function pill(x,y,w,h,r){c.beginPath();c.roundRect?c.roundRect(x,y,w,h,r):c.rect(x,y,w,h);}
const INK='#2a2a2a', PAPER='#ffffff';
// Field is drawn inside a white margin with a thick black frame; the canvas backing
// store follows the on-screen size × devicePixelRatio so lines stay sharp.
const PAD=22, FRAME=9, FW=W+PAD*2, FH=H+PAD*2;
canvas.style.aspectRatio=FW+' / '+FH;
let scale=1, alpha=1;
function fit(){
  const dpr=Math.min(3,window.devicePixelRatio||1), cssW=canvas.clientWidth||FW;
  const pw=Math.max(1,Math.round(cssW*dpr)), ph=Math.max(1,Math.round(cssW*FH/FW*dpr));
  if(canvas.width!==pw||canvas.height!==ph){canvas.width=pw;canvas.height=ph;fieldCache=null;}
  scale=pw/FW;
}
let fieldCache=null,fieldKey=null;
function field(m){
  if(fieldKey===m&&fieldCache)return fieldCache;
  const off=document.createElement('canvas');off.width=canvas.width;off.height=canvas.height;
  const g=off.getContext('2d');
  g.fillStyle=PAPER;g.fillRect(0,0,off.width,off.height);
  g.setTransform(scale,0,0,scale,PAD*scale,PAD*scale);
  g.fillStyle=INK;
  for(const [x,y,w,h] of m.walls){g.beginPath();g.roundRect?g.roundRect(x,y,w,h,Math.min(4,w/2,h/2)):g.rect(x,y,w,h);g.fill();}
  g.strokeStyle=INK;g.lineWidth=FRAME;g.lineJoin='round';
  g.strokeRect(-FRAME/2,-FRAME/2,W+FRAME,H+FRAME);
  fieldKey=m;fieldCache=off;
  return off;
}
const turnTo=(a,b)=>Math.atan2(Math.sin(b-a),Math.cos(b-a));
function view(t){
  if(t.px===undefined||alpha>=1)return t;
  const k=alpha;
  return {...t,x:t.px+(t.x-t.px)*k,y:t.py+(t.y-t.py)*k,heading:t.ph+turnTo(t.ph,t.heading)*k,aim:t.pa+turnTo(t.pa,t.aim)*k};
}
function drawTank(t,tick){
  const {x,y,color}=t, dark=shade(color,-.35);
  if(t.power==='shield'){
    const left=t.powerLeft, blink=left<40&&Math.floor(tick/3)%2;
    if(!blink){c.strokeStyle=color;c.globalAlpha=.55;c.lineWidth=3;c.beginPath();c.arc(x,y,R+7,0,TAU);c.stroke();c.globalAlpha=1;}
  }
  if(t.power==='big'){c.save();c.translate(x,y);c.rotate(t.aim);c.fillStyle=dark;c.beginPath();c.arc(24,0,5,0,TAU);c.fill();c.restore();}
  if(t.power==='boost'){c.fillStyle=color+'33';c.beginPath();c.arc(x,y,R+5,0,TAU);c.fill();}
  c.save();c.translate(x,y);c.rotate(t.heading);
  c.fillStyle=dark;pill(-15,-15,30,8,2);c.fill();pill(-15,7,30,8,2);c.fill();
  c.fillStyle=color;pill(-13,-10,26,20,3);c.fill();
  c.strokeStyle=dark;c.lineWidth=1.5;c.stroke();
  c.restore();
  c.save();c.translate(x,y);c.rotate(t.aim);
  c.fillStyle=dark;
  if(t.power==='spread'){c.save();for(const o of [-.2,.2]){c.rotate(o);c.fillRect(4,-2,17,4);c.rotate(-o);}c.restore();}
  c.fillRect(4,-3,20,6);
  c.beginPath();c.arc(0,0,7,0,TAU);c.fillStyle=shade(color,.25);c.fill();
  c.strokeStyle=dark;c.lineWidth=2;c.stroke();
  c.restore();
  c.font='600 14px "Segoe UI","Microsoft YaHei UI",sans-serif';c.textAlign='center';c.textBaseline='middle';
  const tw=c.measureText(t.name).width;
  const below=y-30<12, ly=below?y+32:y-30, lx=Math.min(W-tw/2-8,Math.max(tw/2+8,x));
  c.lineWidth=4;c.strokeStyle=PAPER;c.strokeText(t.name,lx,ly);
  c.fillStyle=dark;c.fillText(t.name,lx,ly);
  if(t.power){
    const spec=ITEMS[t.power], tag=spec.label+(spec.ammo?' ×'+t.powerLeft:' '+Math.ceil(t.powerLeft/HZ)+'s');
    c.font='600 11px "Segoe UI","Microsoft YaHei UI",sans-serif';
    const py=below?ly+16:y+30;
    c.lineWidth=3;c.strokeStyle=PAPER;c.strokeText(tag,x,py);c.fillStyle='#666';c.fillText(tag,x,py);
  }
  c.textBaseline='alphabetic';
}
function drawItem(item,tick){
  const pulse=1+Math.sin((tick-item.born)/4)*.08, r=ITEM_R*pulse;
  c.fillStyle=INK;c.beginPath();c.arc(item.x,item.y,r,0,TAU);c.fill();
  c.strokeStyle=INK;c.globalAlpha=.25;c.lineWidth=2;c.beginPath();c.arc(item.x,item.y,r+5,0,TAU);c.stroke();c.globalAlpha=1;
  c.fillStyle=PAPER;c.font='700 13px "Microsoft YaHei UI","Segoe UI",sans-serif';c.textAlign='center';c.textBaseline='middle';
  c.fillText(ITEMS[item.type].mark,item.x,item.y+.5);c.textBaseline='alphabetic';
}
function drawWreck(t){
  c.save();c.translate(t.x,t.y);c.rotate(t.heading);
  c.fillStyle='#d6d6d6';pill(-14,-14,28,28,3);c.fill();
  c.strokeStyle='#9a9a9a';c.lineWidth=2.5;c.beginPath();
  c.moveTo(-6,-6);c.lineTo(6,6);c.moveTo(6,-6);c.lineTo(-6,6);c.stroke();
  c.restore();
}
function shade(hex,amount){
  const n=parseInt(hex.slice(1,7),16), f=v=>Math.round(amount<0?v*(1+amount):v+(255-v)*amount);
  return '#'+[n>>16,n>>8&255,n&255].map(v=>f(v).toString(16).padStart(2,'0')).join('');
}
const current=()=>replay?replay.frames[replay.i]:battle;
function paint(){
  const v=current();
  if(!v)return;
  const {map:m,tanks,bullets,effects,tick}=v, items=v.items||[];
  if(v.winners)alpha=1;
  c.setTransform(1,0,0,1,0,0);
  c.drawImage(field(m),0,0);
  c.setTransform(scale,0,0,scale,PAD*scale,PAD*scale);
  if(tick===0&&!match&&!replay){
    c.strokeStyle='#c4c4c4';c.setLineDash([4,5]);c.lineWidth=1.5;
    for(const [x,y] of m.spawns){c.beginPath();c.arc(x,y,20,0,TAU);c.stroke();}
    c.setLineDash([]);
  }
  for(const item of items)drawItem(item,tick);
  for(const t of tanks)if(!t.hp)drawWreck(t);
  for(const b of bullets){
    const bx=b.px===undefined?b.x:b.px+(b.x-b.px)*alpha, by=b.px===undefined?b.y:b.py+(b.y-b.py)*alpha;
    if(b.life<20)c.globalAlpha=Math.max(.25,b.life/20);
    c.beginPath();c.arc(bx,by,b.radius?b.radius:3.5,0,TAU);
    if(b.radius){c.fillStyle=b.color;c.fill();c.strokeStyle='#111';c.lineWidth=2;c.stroke();}
    else{c.fillStyle=b.color;c.fill();c.strokeStyle=shade(b.color,-.28);c.lineWidth=.8;c.stroke();}
    c.globalAlpha=1;
  }
  for(const t of tanks)if(t.hp)drawTank(view(t),tick);
  for(const e of effects){
    const life=e.big?20:12, age=tick-e.tick, k=age/life;
    c.globalAlpha=Math.max(0,1-k);
    if(e.big){
      c.fillStyle=e.color;
      for(let i=0;i<10;i++){const a=i*TAU/10+e.x, d=6+age*3.2;c.beginPath();c.arc(e.x+Math.cos(a)*d,e.y+Math.sin(a)*d,4*(1-k)+1,0,TAU);c.fill();}
      c.strokeStyle=e.color;c.lineWidth=3;c.beginPath();c.arc(e.x,e.y,8+age*2.6,0,TAU);c.stroke();
    } else {
      c.strokeStyle=e.color==='#e7ead8'?'#555':e.color;c.lineWidth=e.pickup?3:2;
      c.beginPath();c.arc(e.x,e.y,(e.pickup?10:3)+age*(e.pickup?2.4:1.6),0,TAU);c.stroke();
    }
    c.globalAlpha=1;
  }
  if(v.winners){
    const names=v.winners.map(id=>tanks[id].name);
    const text=names.length?names.join('、')+(names.length===1?' 获胜':' 并列'):'全员出局，本局无人得分';
    const color=names.length===1?shade(tanks[v.winners[0]].color,-.2):INK;
    c.fillStyle='#ffffffe6';c.fillRect(0,H/2-44,W,88);
    c.fillStyle=INK;c.fillRect(0,H/2-44,W,2);c.fillRect(0,H/2+42,W,2);
    c.textAlign='center';c.textBaseline='middle';
    c.font='700 34px "Segoe UI","Microsoft YaHei UI",sans-serif';c.fillStyle=color;c.fillText(text,W/2,H/2-6);
    c.font='600 13px Consolas,"Microsoft YaHei UI",monospace';c.fillStyle='#777';
    c.fillText('用时 '+formatTime(tick)+(replay?'':match&&match.waiting?' · '+nextHint():''),W/2,H/2+24);
    c.textBaseline='alphabetic';
  }
  if(replay){
    c.font='700 13px Consolas,"Microsoft YaHei UI",monospace';c.textAlign='left';c.textBaseline='middle';
    const tag='▶ 回放 · '+replay.label;const tw=c.measureText(tag).width+18;
    c.fillStyle=INK;pill(10,10,tw,24,12);c.fill();c.fillStyle=PAPER;c.fillText(tag,19,22.5);c.textBaseline='alphabetic';
  }
  $('stageName').textContent=m.name;
  $('clock').textContent=formatTime(tick);
  const pct=Math.min(100,Math.round(tick*100/LIMIT));
  $('fill').style.width=pct+'%';
  $('progress').setAttribute('aria-valuenow',String(pct));
}

function closeBrains(){for(const brain of brains)brain?.close();brains=[];}
function recordFault(tank,error){
  tank.fault=error.message;tank.hp=0;
  runtimeFaults.set(tank.name,error.message);
}
// A compact copy of one frame, used for replays.
function snap(b){
  return {map:b.map,tick:b.tick,winners:b.winners,
    tanks:b.tanks.map(({id,name,color,x,y,heading,aim,hp,px,py,ph,pa,power,powerLeft})=>({id,name,color,x,y,heading,aim,hp,px,py,ph,pa,power,powerLeft})),
    bullets:b.bullets.map(({x,y,px,py,color,radius,bounced,life})=>({x,y,px,py,color,radius,bounced,life})),
    items:b.items.map(i=>({...i})),effects:b.effects.map(e=>({...e}))};
}
const KEEP_REPLAYS=20;
function beginRound(){
  closeBrains();
  battle=makeBattle(roundMap(match.seed,match.index),match.bots,match.seed,match.index);
  match.frames=[snap(battle)];
  brains=match.bots.map((b,i)=>{
    try{return makeBrain(quickjs,b.source,(match.seed+Math.imul(match.index+1,0x9e3779b9))>>>0);}
    catch(e){recordFault(battle.tanks[i],e);return null;}
  });
  $('roundText').textContent=roundLabel()+(map().random?' · 难度 '+(battle.map.level+1):'');
}
function roundDone(){
  closeBrains();
  const winners=battle.winners;
  for(const s of scores)s.kills+=battle.tanks[s.id].kills;
  for(const id of winners){
    scores[id].points+=winners.length===1?3:1;
    if(winners.length===1)scores[id].wins++;
  }
  const names=winners.map(id=>scores[id].name);
  const result=names.length?names.join('、')+(names.length===1?' 获胜':' 并列'):'全员出局，本局无人得分';
  history.push({round:match.index+1,result,time:formatTime(battle.tick),frames:match.frames});
  for(let i=0;i<history.length-KEEP_REPLAYS;i++)history[i].frames=null;
  match.frames=null;
  showHistory();scoreTable(scores);
  tell(result+(runtimeFaults.size?' · '+faultText():''));
}
function faultText(){
  return [...runtimeFaults].map(([name,error])=>name+'（'+error+'）').join('、');
}
const roundBusy=()=>!!match&&!match.waiting;
function showHistory(){
  $('results').hidden=!history.length;
  $('history').replaceChildren(...[...history].reverse().map(entry=>{
    const tr=el('tr');tr.append(el('td',entry.round),el('td',entry.result),el('td',entry.time));
    const cell=el('td'), button=el('button','回放','quiet small');
    button.disabled=!entry.frames||roundBusy();button.title=entry.frames?'回放第 '+entry.round+' 局':'只保留最近 '+KEEP_REPLAYS+' 局的回放';
    button.onclick=()=>startReplay(entry);
    cell.append(button);tr.append(cell);return tr;
  }));
}
let nextTimer=null;
function cancelAdvance(){
  clearTimeout(nextTimer);
  nextTimer=null;
}
function nextHint(){
  return nextTimer!==null?'即将自动开启下一局':'点击「下一局」继续';
}
function scheduleAdvance(){
  cancelAdvance();
  if(!match?.waiting||replay)return;
  if($('autoNext').checked){
    nextTimer=setTimeout(()=>{
      if(match?.waiting&&!replay&&$('autoNext').checked)nextRound();
    },1500);
  }
  $('roundText').textContent=roundLabel()+'结束 · '+nextHint();
}
$('autoNext').onchange=()=>{scheduleAdvance();paint();};

function finish(stopped=false){
  cancelAdvance();
  match=null;paused=false;replay=null;closeBrains();updateControls();roster();showHistory();
  $('live').classList.remove('on');$('stageState').textContent=stopped?'已停止':'赛程结束';
  $('roundText').textContent='已完成 '+history.length+' 局';paint();
  if(!stopped){
    const high=Math.max(...scores.map(s=>s.points));
    const top=scores.filter(s=>s.points===high).map(s=>s.name);
    tell((high?top.join('、')+(top.length>1?' 并列第一':' 位列第一')+' · '+high+' 分':'赛程结束 · 无有效得分')+
      (runtimeFaults.size?' · '+faultText():''),runtimeFaults.size>0);
  } else tell('已停止比赛，保留已完成的对局。');
}

function simulate(){
  const inputs=battle.tanks.map(t=>{
    if(!t.hp)return {};
    try{return brains[t.id].act(observe(battle,t));}
    catch(e){return {failure:e};}
  });
  for(const t of battle.tanks)if(inputs[t.id].failure)recordFault(t,inputs[t.id].failure);
  for(const t of battle.tanks){t.px=t.x;t.py=t.y;t.ph=t.heading;t.pa=t.aim;}
  for(const b of battle.bullets){b.px=b.x;b.py=b.y;}
  advance(battle,inputs);
  match.frames.push(snap(battle));
}

// ---------- animation loop: runs only while a round or a replay is playing ----------
const STEP=1000/HZ;
let prev=0,bank=0,running=false;
function kick(){if(running)return;running=true;prev=performance.now();bank=0;requestAnimationFrame(frame);}
function frame(now){
  const elapsed=Math.min(100,now-prev);prev=now;
  if(!paused){
    if(replay)stepReplay(elapsed);
    else if(roundBusy())stepMatch(elapsed);
  }
  paint();
  if((replay&&!replay.done)||roundBusy())requestAnimationFrame(frame);else running=false;
}
function stepMatch(elapsed){
  const speed=$('speed').value, fast=speed==='max';
  bank+=elapsed*(fast?1:Number(speed));
  const due=fast?60:Math.floor(bank/STEP);
  if(!fast)bank%=STEP;
  const until=performance.now()+13;
  for(let i=0;i<due&&!battle.winners;i++){
    simulate();
    if(performance.now()>until)break;
  }
  alpha=fast?1:Math.min(1,bank/STEP);
  if(!battle.winners)return;
  alpha=1;roundDone();
  if(match.index+1>=match.total){finish();return;}
  match.waiting=true;
  $('live').classList.remove('on');
  $('stageState').textContent='本局结束';
  scheduleAdvance();
  updateControls();showHistory();
}
function stepReplay(elapsed){
  const speed=$('speed').value, mult=speed==='max'?8:Number(speed);
  replay.bank+=elapsed*mult;
  const steps=Math.floor(replay.bank/STEP);replay.bank-=steps*STEP;
  replay.i=Math.min(replay.frames.length-1,replay.i+steps);
  alpha=Math.min(1,replay.bank/STEP);
  if(replay.i>=replay.frames.length-1){
    replay.done=true;alpha=1;
    $('stageState').textContent='回放结束';updateControls();
  }
}
let stateBeforeReplay='';
function startReplay(entry){
  if(!entry?.frames||roundBusy())return;
  cancelAdvance();
  if(match?.waiting)$('roundText').textContent=roundLabel()+'结束 · 回放期间暂停推进';
  if(!replay)stateBeforeReplay=$('stageState').textContent;
  replay={frames:entry.frames,i:0,bank:0,done:false,label:'第 '+entry.round+' 局'};
  paused=false;alpha=1;
  $('stageState').textContent='回放中';updateControls();kick();
}
function exitReplay(){
  replay=null;paused=false;alpha=1;
  $('stageState').textContent=stateBeforeReplay||'待命';
  scheduleAdvance();
  updateControls();paint();
}
$('start').onclick=()=>{
  if(!$('seed').reportValidity())return;
  runtimeFaults.clear();
  const selected=chosen();
  if(selected.length<2||selected.length>map().spawns.length)return;
  cancelAdvance();
  if(match){closeBrains();match=null;}
  replay=null;paused=false;
  match={bots:selected,index:0,total:Number($('rounds').value)||Infinity,seed:Number($('seed').value)||0,waiting:false,frames:null};
  scores=selected.map((b,id)=>({...withScore(b),id}));history=[];
  showHistory();scoreTable(scores);beginRound();updateControls();roster();paint();
  $('live').classList.add('on');$('stageState').textContent='比赛中';
  tell('一击即毁 · 子弹会反弹 · 每局最长 '+LIMIT/HZ+' 秒 · 可随时勾选或取消「自动开启下一局」'+(Number.isFinite(match.total)?'。':'，局数不限，点击「停止」或「重新开始」结束本场。')+(map().random?' 随机迷宫会随局数变得越来越复杂。':''));
  kick();
};
$('next').onclick=nextRound;
function nextRound(){
  cancelAdvance();
  if(!match||!match.waiting)return;
  if(replay){replay=null;}
  match.index++;match.waiting=false;paused=false;
  beginRound();
  $('live').classList.add('on');$('stageState').textContent='比赛中';
  updateControls();showHistory();kick();
}
$('replay').onclick=()=>{
  const last=[...history].reverse().find(e=>e.frames);
  if(replay&&replay.done){replay.i=0;replay.bank=0;replay.done=false;$('stageState').textContent='回放中';updateControls();kick();return;}
  startReplay(last);
};
$('pause').onclick=()=>{
  paused=!paused;updateControls();
  if(replay)$('stageState').textContent=paused?'回放暂停':'回放中';
  else $('stageState').textContent=paused?'暂停':'比赛中';
  if(!paused)kick();
};
$('stop').onclick=()=>{ if(replay)exitReplay(); else if(match)finish(true); };
$('map').onchange=preview;
$('seed').onchange=preview;
$('demo').onclick=()=>{
  bots=bots.filter(b=>!b.key.startsWith('demo-')).map(b=>({...b,enabled:false}));
  bots.unshift(...EXAMPLES.map(b=>({...b})));
  backup('circuit-bots-v1',bots);preview();tell('已选中三个示例机器人。');
};
$('import').onclick=()=>$('botFile').click();
const nameDialog=$('nameDialog');
function askName(fileName,suggested){
  return new Promise(resolve=>{
    $('nameFile').textContent='文件：'+fileName+' · 名称会显示在名单、战场和积分榜上';
    $('nameInput').value=suggested;$('nameError').textContent='';
    let done=false;
    const finish=value=>{if(done)return;done=true;nameDialog.onclose=null;resolve(value);};
    $('nameForm').onsubmit=e=>{
      e.preventDefault();
      const name=$('nameInput').value.trim(), problem=nameProblem(name);
      if(problem){$('nameError').textContent=problem;$('nameInput').focus();return;}
      nameDialog.close();finish(name);
    };
    $('nameInput').oninput=()=>{$('nameError').textContent='';};
    $('nameSkip').onclick=()=>{nameDialog.close();finish(null);};
    nameDialog.onclose=()=>finish(null);
    nameDialog.showModal();$('nameInput').select();
  });
}
function suggestName(source,fileName){
  const tag=source.slice(0,2048).match(/@name[ \t:：]+([^\r\n*]+)/);
  let name=(tag?tag[1]:fileName.replace(/\.js$/i,'')).trim().slice(0,NAME_MAX);
  if(!name)name='机器人';
  if(!nameProblem(name))return name;
  for(let n=2;;n++){
    const v=name.slice(0,NAME_MAX-String(n).length-1)+' '+n;
    if(!nameProblem(v))return v;
  }
}
$('botFile').onchange=async()=>{
  const files=[...$('botFile').files];$('botFile').value='';
  importBusy=true;updateControls();roster();
  const errors=[];let added=0,skipped=0;
  for(const file of files){
    let brain;
    try{
      if(!/\.js$/i.test(file.name)||file.size>MAX_SOURCE)throw Error('请选择 1 MiB 以内的 .js 文件');
      if(bots.length>=24)throw Error('机器人库最多保留 24 项');
      const source=await file.text();
      brain=makeBrain(quickjs,source,2026);
      const sample=makeBattle(roundMap(2026,0),EXAMPLES,2026,0);
      brain.act(observe(sample,sample.tanks[0]),{validate:true});
      brain.close();brain=null;
      const name=await askName(file.name,suggestName(source,file.name));
      if(name===null){skipped++;continue;}
      const key='file-'+Date.now().toString(36)+Math.random().toString(36).slice(2,7);
      bots.push({name,key,source,enabled:chosen().length<map().spawns.length});
      added++;
    }catch(e){errors.push(file.name+'（'+e.message+'）');}finally{brain?.close();}
  }
  backup('circuit-bots-v1',bots);importBusy=false;preview();
  tell([added?'已导入 '+added+' 个机器人。':'',skipped?'跳过 '+skipped+' 个文件。':'',...errors].filter(Boolean).join(' '),!!errors.length);
};
$('mapImport').onclick=()=>$('mapFile').click();
$('mapFile').onchange=async()=>{
  const [file]=$('mapFile').files;$('mapFile').value='';
  if(!file)return;
  importBusy=true;updateControls();roster();
  try{
    if(file.size>32768)throw Error('地图文件不得超过 32 KB。');
    if(maps.length>=23)throw Error('最多可导入 20 张地图。');
    const m=readMap(JSON.parse(await file.text()));
    if(maps.some(p=>p.name===m.name))throw Error('地图名已存在。');
    maps.push(m);backup('circuit-maps-v1',maps.slice(MAPS.length));renderMaps(maps.length-1);
    tell('已选中地图「'+m.name+'」。');
  }catch(e){tell('地图导入失败。'+e.message,true);}
  finally{importBusy=false;preview();}
};
$('export').onclick=()=>{
  const escape=v=>'"'+String(v).replace(/^[=+\-@\t\r]/,"'$&").replaceAll('"','""')+'"';
  const text=[['排名','机器人','积分','胜局','击毁'],...[...scores].sort((a,b)=>b.points-a.points||b.wins-a.wins||b.kills-a.kills).map((s,i)=>[i+1,s.name,s.points,s.wins,s.kills]),[],['局数','结果','比赛用时'],...history.map(e=>[e.round,e.result,e.time])].map(row=>row.map(escape).join(',')).join('\r\n');
  const url=URL.createObjectURL(new Blob(['\ufeff',text],{type:'text/csv;charset=utf-8'}));
  const link=el('a');link.href=url;link.download='坦克竞技场-比赛结果.csv';link.click();
  setTimeout(()=>URL.revokeObjectURL(url),1000);
};
renderMaps();fit();preview();
new ResizeObserver(()=>{const w=canvas.width;fit();if(canvas.width!==w)paint();}).observe(canvas);
matchMedia('(resolution: '+devicePixelRatio+'dppx)').addEventListener?.('change',()=>{fit();paint();});
vmReady.then(q=>{quickjs=q;updateControls();},()=>tell('机器人运行环境加载失败。请用新版 Edge 或 Chrome 打开。',true));
