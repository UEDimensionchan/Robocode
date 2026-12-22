import {MAPS,MODES,HZ,LIMIT,PALETTE,ITEMS,ITEM_EVERY,ITEM_MAX,readMap,randomMaze,makeBattle,observe,advance} from './engine.mjs';
import {vmReady,makeBrain,MAX_SOURCE,EXAMPLES} from './bots.mjs';
import {ITEM_COLORS,fit,drawBattle} from './renderer.mjs';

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
let brains=[], importBusy=false, alpha=1;
const runtimeFaults=new Map();
const seriesByMode={normal:{history:[],scores:[]},items:{history:[],scores:[]}};
let mode='normal';
let series=seriesByMode[mode];
const modes=document.querySelectorAll('input[name=mode]');

function selectMode(value){
  mode=value;
  series=seriesByMode[mode];
  $('legend').hidden=mode!=='items';
  $('modeRule').textContent=mode==='items'
    ? '道具赛 · 每 '+ITEM_EVERY/HZ+' 秒刷新，场上最多 '+ITEM_MAX+' 个'
    : '普通赛 · 全程无道具';
  $('historyTitle').textContent=MODES[mode]+' · 比赛记录';
  tell('');
  preview();
  showHistory();
}
for(const [type,spec] of Object.entries(ITEMS)){
  const label=el('span',spec.label);
  label.style.setProperty('--item',ITEM_COLORS[type]);
  $('legend').append(label);
}
for(const radio of modes){
  radio.onchange=()=>selectMode(radio.value);
}

function chosen(){
  const selected=bots.filter(b=>b.enabled).map(b=>({...b}));
  const used=new Set(selected.map(b=>b.color));
  // Keep each automatic slot's original color unless a custom choice reserves it.
  for(const [i,bot] of selected.entries()){
    if(!bot.color && PALETTE[i] && !used.has(PALETTE[i])){
      bot.color=PALETTE[i];
      used.add(bot.color);
    }
  }
  const available=PALETTE.filter(color=>!used.has(color));
  for(const bot of selected)bot.color??=available.shift()??'#656f7e';
  return selected;
}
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
  const active=!!match, count=chosen().length, busy=roundBusy();
  const locked=active||importBusy||!!replay;
  $('start').disabled=importBusy||!!replay||!quickjs||count<2||count>map().spawns.length;
  $('startLabel').textContent=active?'重新开始':'开始比赛';
  for(const radio of modes)radio.disabled=locked;
  $('modes').title=replay?'退出回放后可切换赛制':active?'停止比赛后可切换赛制':'';
  $('start').title=active?'结束当前比赛并从第 1 局重新开始':'';
  for(const id of ['map','rounds','seed','mapImport','demo']) $(id).disabled=locked;
  $('import').disabled=locked||!quickjs;
  $('next').hidden=!(match&&match.waiting);
  $('replay').disabled=busy||importBusy||!series.history.length||!!(replay&&!replay.done);
  $('replayLabel').textContent=replay?.done?'重播':'回放本局';
  $('history').inert=busy||importBusy;
  $('pause').disabled=!(busy||(replay&&!replay.done));
  $('stop').disabled=!(active||replay);
  $('stopLabel').textContent=replay?'退出回放':'停止';
  $('pauseLabel').textContent=paused?'继续':'暂停';
  $('pausePath').setAttribute('d',paused?'M7 5v14l11-7z':'M8 5v14M16 5v14');
  $('live').classList.toggle('on',!paused&&(busy||!!(replay&&!replay.done)));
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
const colorDialog=$('colorDialog'), colorHex=$('colorHex'), colorPicker=$('customColor');
const colorPreview=tankIcon('');
$('colorTitle').prepend(colorPreview);
function showColor(color,{typing=false}={}){
  colorPreview.style.color=color;
  colorPicker.value=color;
  if(!typing)colorHex.value=color.toUpperCase();
  for(const swatch of $('swatches').children){
    swatch.setAttribute('aria-pressed',String(swatch.value===color));
  }
}
for(const color of PALETTE){
  const swatch=el('button');
  swatch.type='button';
  swatch.value=color;
  swatch.style.backgroundColor=color;
  swatch.title=color.toUpperCase();
  swatch.setAttribute('aria-label',swatch.title);
  swatch.onclick=()=>showColor(color);
  $('swatches').append(swatch);
}
colorPicker.oninput=()=>showColor(colorPicker.value);
colorHex.oninput=()=>{
  if(colorHex.validity.valid)showColor('#'+colorHex.value.replace('#','').toLowerCase(),{typing:true});
};
$('cancelColor').onclick=()=>colorDialog.close();
function editColor(bot,color){
  $('colorName').textContent=bot.name;
  showColor(color);
  function save(){
    backup('circuit-bots-v1',bots);
    colorDialog.close();
    preview({selectionOnly:true});
  }
  $('colorForm').onsubmit=event=>{
    event.preventDefault();
    bot.color=colorPicker.value;
    save();
  };
  $('autoColor').onclick=()=>{
    delete bot.color;
    save();
  };
  colorDialog.showModal();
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
  if(match||importBusy||replay)return;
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
  preview();
  tell('已将「'+old+'」改名为「'+name+'」。');
}
function refreshSelection(){
  const enabled=chosen();
  $('count').textContent=enabled.length+' / '+map().spawns.length;
  $('count').title='已选 '+enabled.length+' 台，地图可容纳 '+map().spawns.length+' 台';
  const colors=new Map(enabled.map(b=>[b.key,b.color]));
  for(const [index,bot] of bots.entries()){
    const row=$('roster').children[index];
    row.classList.toggle('off',!bot.enabled);
    const button=row.querySelector('.tank-color');
    const color=colors.get(bot.key)??bot.color;
    button.value=color??PALETTE[index%PALETTE.length];
    button.style.color=color??'#656f7e';
  }
}
function roster(){
  const locked=!!match||importBusy||!!replay;
  $('roster').replaceChildren(...bots.map((b,i)=>{
    const row=el('div',undefined,'bot'), check=el('input');
    check.type='checkbox';check.id='bot-'+i;check.checked=b.enabled;check.disabled=locked;
    check.onchange=()=>{
      b.enabled=check.checked;
      backup('circuit-bots-v1',bots);
      preview({selectionOnly:true});
    };
    const colorButton=el('button',undefined,'tank-color');
    colorButton.type='button';
    colorButton.disabled=locked;
    colorButton.title='修改「'+b.name+'」的坦克颜色';
    colorButton.setAttribute('aria-label',colorButton.title);
    colorButton.setAttribute('aria-haspopup','dialog');
    colorButton.append(tankIcon(''));
    colorButton.onclick=()=>editColor(b,colorButton.value);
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
      check.setAttribute('aria-label','选择 '+b.name);
      label.append(b.name);
      if(b.key.startsWith('demo-'))label.append(el('small','示例'));
      label.ondblclick=e=>{e.preventDefault();startRename(b);};
    }
    const rename=el('button',undefined,'icon-btn');rename.type='button';
    rename.innerHTML='<svg class="icon" viewBox="0 0 24 24" aria-hidden="true"><path d="m4 16 12-12a2.8 2.8 0 0 1 4 4L8 20l-5 1zM14 6l4 4"/></svg>';
    rename.disabled=locked||editing===b;rename.title='改名';rename.setAttribute('aria-label','重命名 '+b.name);
    rename.onclick=()=>startRename(b);
    const remove=el('button','×','icon-btn remove');remove.type='button';
    remove.disabled=locked;remove.title='移除';remove.setAttribute('aria-label','移除 '+b.name);
    remove.onclick=()=>{bots=bots.filter(v=>v!==b);backup('circuit-bots-v1',bots);preview();};
    row.append(check,colorButton,label,rename,remove);
    return row;
  }));
  refreshSelection();
}
function ranked(entries){
  const sorted=[...entries].sort((a,b)=>b.points-a.points||b.wins-a.wins||b.kills-a.kills);
  let rank=1;
  return sorted.map((entry,i)=>{
    if(!series.history.length||entry.points!==sorted[i-1]?.points)rank=i+1;
    return {...entry,rank};
  });
}
function scoreTable(entries) {
  const count=series.history.length;
  $('scoreMode').textContent=MODES[mode]+(count?' · '+(match?'':'上场 ')+count+' 局':'');
  const sorted=ranked(entries);
  const top=sorted[0]?.points||0;
  $('scores').replaceChildren(...sorted.map(s=>{
    const row=el('tr',undefined,top&&s.points===top?'lead':''), name=el('td'), label=el('div',undefined,'name'),dot=tankIcon(s.color);
    label.append(dot,el('span',s.name));name.append(label);
    const rank=el('td');rank.append(el('span',String(s.rank),'rank'));
    row.append(rank,name,el('td',s.wins),el('td',s.kills),el('td',s.points));
    return row;
  }));
}
const withScore=({name,color},id)=>({id,name,color,wins:0,kills:0,points:0});
function preview({selectionOnly=false}={}){
  replay=null;paused=false;alpha=1;
  const selected=chosen(),capacity=map().spawns.length;
  const seed=Number($('seed').value)||0;
  battle=makeBattle(roundMap(seed,0),selected.slice(0,capacity),seed,0,mode);
  // Recorded results belong to the last tournament, even while preparing the next one.
  scoreTable(series.history.length?series.scores:selected.slice(0,capacity).map(withScore));
  $('stageState').textContent='待命';
  const ready=selected.length>=2 && selected.length<=capacity;
  $('roundText').textContent=ready?'准备就绪':'请选择 2 至 '+capacity+' 台机器人';
  if(selectionOnly)refreshSelection();
  else roster();
  updateControls();paint();
}

function formatTime(tick){
  const tenths=Math.floor(tick*10/HZ);
  const minutes=String(Math.floor(tenths/600)).padStart(2,'0');
  const seconds=String(Math.floor(tenths/10)%60).padStart(2,'0');
  return minutes+':'+seconds+'.'+tenths%10;
}
function resultText({winners,tanks}){
  const names=winners.map(id=>tanks[id].name);
  if(!names.length)return '全员出局，本局无人得分';
  return names.join('、')+(names.length===1?' 获胜':' 并列');
}
function setText(id,value){
  const node=$(id);
  if(node.textContent!==value)node.textContent=value;
}
function paint(){
  const state=replay?replay.frames[replay.i]:battle;
  if(!state)return;
  const {tick,map,tanks,winners}=state;
  const time=formatTime(tick);
  drawBattle(state,{
    alpha:winners?1:alpha,
    preview:!tick&&!match&&!replay,
    replayLabel:replay?.label,
    result:winners?resultText(state):'',
    hint:'用时 '+time+(!replay&&match?.waiting?' · '+nextHint():'')
  });
  setText('stageName',map.name);
  setText('clock',time);
  setText('alive','存活 '+tanks.filter(t=>t.hp).length+' / '+tanks.length);
  const pct=String(Math.min(100,Math.floor(tick*100/LIMIT)));
  if($('fill').style.width!==pct+'%'){
    $('fill').style.width=pct+'%';
    $('progress').setAttribute('aria-valuenow',pct);
  }
}

function closeBrains(){for(const brain of brains)brain?.close();brains=[];}
function recordFault(tank,error){
  tank.fault=error.message;tank.hp=0;
  runtimeFaults.set(tank.name,error.message);
}
// A compact copy of one frame, used for replays.
function snap(b){
  return {map:b.map,mode:b.mode,tick:b.tick,winners:b.winners,
    tanks:b.tanks.map(({id,name,color,x,y,heading,hp,px,py,ph,power,powerLeft})=>({id,name,color,x,y,heading,hp,px,py,ph,power,powerLeft})),
    bullets:b.bullets.map(({x,y,px,py,color,radius,life})=>({x,y,px,py,color,radius,life})),
    items:b.items.slice(),effects:b.effects.slice()};
}
const KEEP_REPLAYS=20;
function beginRound(){
  closeBrains();
  battle=makeBattle(roundMap(match.seed,match.index),match.bots,match.seed,match.index,match.mode);
  brains=match.bots.map((b,i)=>{
    try{return makeBrain(quickjs,b.source,(match.seed+Math.imul(match.index+1,0x9e3779b9))>>>0);}
    catch(e){recordFault(battle.tanks[i],e);return null;}
  });
  match.frames=[snap(battle)];
  bank=0;
  $('stageState').textContent='比赛中';
  $('roundText').textContent=MODES[match.mode]+' · '+roundLabel();
  updateControls();
  paint();
  kick();
}
function roundDone(){
  closeBrains();
  const {scores,history}=series;
  const winners=battle.winners;
  for(const s of scores)s.kills+=battle.tanks[s.id].kills;
  for(const id of winners){
    scores[id].points+=winners.length===1?3:1;
    if(winners.length===1)scores[id].wins++;
  }
  const result=resultText(battle);
  const entry={round:match.index+1,result,time:formatTime(battle.tick),frames:match.frames};
  history.push(entry);
  match.frames=null;
  $('results').hidden=false;
  $('history').prepend(historyRow(entry));
  if(history.length>KEEP_REPLAYS){
    const expired=history[history.length-KEEP_REPLAYS-1];
    expired.frames=null;
    $('history').children[KEEP_REPLAYS].replaceWith(historyRow(expired));
  }
  scoreTable(scores);
  tell(result+(runtimeFaults.size?' · '+faultText():''),runtimeFaults.size>0);
}
function faultText(){
  return [...runtimeFaults].map(([name,error])=>name+'（'+error+'）').join('、');
}
const roundBusy=()=>!!match&&!match.waiting;
function historyRow(entry){
  const tr=el('tr');
  tr.append(el('td',entry.round),el('td',entry.result),el('td',entry.time));
  const cell=el('td'), button=el('button','回放','quiet small');
  button.disabled=!entry.frames;
  button.title=entry.frames?'回放第 '+entry.round+' 局':'只保留最近 '+KEEP_REPLAYS+' 局的回放';
  button.onclick=()=>startReplay(entry);
  cell.append(button);
  tr.append(cell);
  return tr;
}
function showHistory(){
  $('results').hidden=!series.history.length;
  $('history').replaceChildren(...[...series.history].reverse().map(historyRow));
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
  const {scores,history}=series;
  cancelAdvance();
  match=null;paused=false;replay=null;closeBrains();updateControls();roster();
  $('stageState').textContent=stopped?'已停止':'赛程结束';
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
  for(const t of battle.tanks){t.px=t.x;t.py=t.y;t.ph=t.heading;}
  for(const b of battle.bullets){b.px=b.x;b.py=b.y;}
  advance(battle,inputs);
  match.frames.push(snap(battle));
}

// ---------- animation loop: runs only while a round or a replay is playing ----------
const STEP=1000/HZ;
let prev=0,bank=0,running=false;
function kick(){
  prev=performance.now();
  if(running)return;
  running=true;
  requestAnimationFrame(frame);
}
function frame(now){
  const elapsed=Math.max(0,Math.min(100,now-prev));
  prev=now;
  if(!paused){
    if(replay&&!replay.done)stepReplay(elapsed);
    else if(roundBusy())stepMatch(elapsed);
    paint();
  }
  running=!paused&&((!!replay&&!replay.done)||roundBusy());
  if(running)requestAnimationFrame(frame);
}
function stepMatch(elapsed){
  const speed=$('speed').value, fast=speed==='max';
  bank=fast?0:Math.min(8*STEP,bank+elapsed*Number(speed));
  const due=fast?60:Math.floor(bank/STEP);
  const until=performance.now()+13;
  for(let i=0;i<due&&!battle.winners;i++){
    simulate();
    if(!fast)bank-=STEP;
    if(performance.now()>until)break;
  }
  alpha=fast?1:Math.min(1,bank/STEP);
  if(!battle.winners)return;
  alpha=1;roundDone();
  if(match.index+1>=match.total){finish();return;}
  match.waiting=true;
  $('stageState').textContent='本局结束';
  scheduleAdvance();
  updateControls();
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
  if(!entry?.frames||roundBusy()||importBusy)return;
  cancelAdvance();
  if(match?.waiting)$('roundText').textContent=roundLabel()+'结束 · 回放期间暂停推进';
  if(!replay)stateBeforeReplay=$('stageState').textContent;
  replay={frames:entry.frames,i:0,bank:0,done:false,label:'第 '+entry.round+' 局'};
  paused=false;alpha=1;
  $('stageState').textContent='回放中';roster();updateControls();kick();
}
function exitReplay(){
  replay=null;paused=false;alpha=1;
  $('stageState').textContent=stateBeforeReplay||'待命';
  scheduleAdvance();
  roster();updateControls();paint();
}
$('start').onclick=()=>{
  if(!$('seed').reportValidity())return;
  runtimeFaults.clear();
  const selected=chosen();
  if(selected.length<2||selected.length>map().spawns.length)return;
  cancelAdvance();
  replay=null;paused=false;
  match={mode,bots:selected,index:0,total:Number($('rounds').value)||Infinity,seed:Number($('seed').value)||0,waiting:false,frames:null};
  series.scores=selected.map(withScore);
  series.history=[];
  showHistory();
  scoreTable(series.scores);
  roster();
  tell('');
  beginRound();
};
$('next').onclick=nextRound;
function nextRound(){
  cancelAdvance();
  if(!match?.waiting)return;
  replay=null;
  match.index++;
  match.waiting=false;
  paused=false;
  tell('');
  beginRound();
}
$('replay').onclick=()=>{
  if(replay?.done){
    replay.i=0;replay.bank=0;replay.done=false;
    $('stageState').textContent='回放中';
    updateControls();kick();
  } else startReplay(series.history.at(-1));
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
    // Wait for the dialog's close event before reusing it for the next file.
    nameDialog.returnValue='';
    nameDialog.onclose=()=>resolve(nameDialog.returnValue||null);
    $('nameForm').onsubmit=e=>{
      e.preventDefault();
      const name=$('nameInput').value.trim(), problem=nameProblem(name);
      if(problem){$('nameError').textContent=problem;$('nameInput').focus();return;}
      nameDialog.close(name);
    };
    $('nameInput').oninput=()=>{$('nameError').textContent='';};
    $('nameSkip').onclick=()=>nameDialog.close();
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
      const sample=makeBattle(roundMap(2026,0),EXAMPLES.slice(0,map().spawns.length),2026,0,mode);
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
  const rows=[
    ['赛制','排名','机器人','积分','胜局','击毁'],
    ...ranked(series.scores).map(s=>[MODES[mode],s.rank,s.name,s.points,s.wins,s.kills]),
    [],
    ['赛制','局数','结果','比赛用时'],
    ...series.history.map(e=>[MODES[mode],e.round,e.result,e.time])
  ];
  const text=rows.map(row=>row.map(escape).join(',')).join('\r\n');
  const url=URL.createObjectURL(new Blob(['\ufeff',text],{type:'text/csv;charset=utf-8'}));
  const link=el('a');
  link.href=url;
  link.download='坦克竞技场-'+MODES[mode]+'-比赛结果.csv';
  link.click();
  setTimeout(()=>URL.revokeObjectURL(url),1000);
};

const fullscreen=$('fullscreen');
fullscreen.hidden=!document.fullscreenEnabled;
fullscreen.onclick=async()=>{
  try{
    if(document.fullscreenElement)await document.exitFullscreen();
    else await $('stage').requestFullscreen();
  }catch{tell('浏览器未能切换全屏。',true);}
};
document.addEventListener('fullscreenchange',()=>{
  const active=!!document.fullscreenElement;
  fullscreen.title=active?'退出全屏':'全屏';
  fullscreen.setAttribute('aria-label',fullscreen.title);
  if(active)document.querySelector('.transport').prepend($('start'));
  else document.querySelector('.controls').append($('start'));
});

renderMaps();
fit();
selectMode(document.querySelector('input[name=mode]:checked').value);
new ResizeObserver(()=>{fit();paint();}).observe($('board'));
window.addEventListener('resize',()=>{fit();paint();});
vmReady.then(q=>{quickjs=q;updateControls();},()=>tell('机器人运行环境加载失败。请用新版 Edge 或 Chrome 打开。',true));
