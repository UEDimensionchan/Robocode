import variant from '@jitl/quickjs-singlefile-browser-release-sync';
import {newQuickJSWASMModuleFromVariant} from 'quickjs-emscripten-core';

export const vmReady = newQuickJSWASMModuleFromVariant(variant);
export const MAX_SOURCE = 1024 * 1024;

export function makeBrain(quickjs,source,seed){
  const runtime=quickjs.newRuntime();
  runtime.setMemoryLimit(32*1024*1024);
  runtime.setMaxStackSize(512*1024);
  const initLimit=2560, turnLimit=2048;
  let checks=0, limit=initLimit, firstTurn=true, consecutiveTimeouts=0;
  runtime.setInterruptHandler(()=>++checks>limit);
  const ctx=runtime.newContext();
  const get = result => {
    if(result.error){result.error.dispose(); throw Error(checks>limit?'计算超限':'脚本执行错误');}
    return result.value;
  };
  let callback;
  try {
    callback=get(ctx.evalCode(`
      (() => {
        const parse=JSON.parse, stringify=JSON.stringify;
        let s=${seed>>>0};
        Math.random=() => {s=(Math.imul(s,1664525)+1013904223)>>>0;return s/4294967296};
        globalThis.Date=undefined;
        const step=(() => { 'use strict';
          ${source}
          return typeof decide==='function' ? decide : null;
        })();
        if (!step) return null;
        return input => {
          const a=step(parse(input));
          if (!a || typeof a!=='object') return null;
          const {move,turn,aim,fire}=a;
          return stringify([typeof move==='number'?move:0,typeof turn==='number'?turn:0,typeof aim==='number'?aim:null,fire===true]);
        };
      })()`, 'bot.js', {type:'global'}));
    if(ctx.typeof(callback)!=='function') throw Error('缺少 decide(state) 函数');
  } catch(e) {
    callback?.dispose();
    ctx.dispose();
    runtime.dispose();
    throw e;
  }
  return {
    act(state,{validate=false}={}){
      checks=0;
      limit=firstTurn?initLimit:turnLimit;
      firstTurn=false;
      const input=ctx.newString(JSON.stringify(state));
      try {
        const result=get(ctx.callFunction(callback,ctx.undefined,input));
        try{
          if(ctx.typeof(result)!=='string') throw Error('decide 必须返回动作对象');
          const value=ctx.getString(result);
          if(value.length>2048) throw Error('动作返回值超长');
          const [move,turn,aim,fire]=JSON.parse(value);
          consecutiveTimeouts=0;
          return {move,turn,aim,fire};
        } finally {result.dispose();}
      } catch(e){
        if(!validate && checks>limit && ++consecutiveTimeouts<12) return {};
        throw e;
      } finally {input.dispose();}
    },
    close(){callback.dispose();ctx.dispose();runtime.dispose();},
  };
}

export const EXAMPLES = [['巡锋',0],['侧翼',1],['游击',2]].map(([name,mode])=>({
  name,key:'demo-'+mode, enabled:true,
  source:`
const mode=${mode};
let route=null, routeAt=-99;
const delta=(a,b)=>Math.atan2(Math.sin(a-b),Math.cos(a-b));
function clear(state,x,y,tx,ty,pad=0){
  if(tx<16 || ty<16 || tx>state.width-16 || ty>state.height-16) return false;
  const dx=tx-x,dy=ty-y;
  for(const [a,b,w,h] of state.walls){
    let lo=0,hi=1;
    for(const [p,d,min,max] of [[x,dx,a-pad,a+w+pad],[y,dy,b-pad,b+h+pad]]){
      if(!d){if(p<min || p>max){lo=2;break;}continue;}
      const q=(min-p)/d,r=(max-p)/d;
      lo=Math.max(lo,Math.min(q,r));hi=Math.min(hi,Math.max(q,r));
      if(lo>hi) break;
    }
    if(lo<=hi) return false;
  }
  return true;
}
function decide(s){
  const me=s.self;
  const distance=t=>Math.hypot(t.x-me.x,t.y-me.y);
  const enemies=s.enemies.slice().sort((a,b)=>distance(a)-distance(b));
  const seen=enemies.find(e=>clear(s,me.x,me.y,e.x,e.y));
  const enemy=seen||enemies[0];
  if(!enemy) return {};
  const aim=Math.atan2(enemy.y-me.y,enemy.x-me.x);
  let want=aim;
  if(seen && mode===1 && distance(seen)<330) want+=1.22;
  if(seen && mode===2 && distance(seen)<210) want-=1.5;
  if(!seen && route && s.tick-routeAt<8 && Math.hypot(route[0]-me.x,route[1]-me.y)>20){
    want=Math.atan2(route[1]-me.y,route[0]-me.x);
  } else if(!seen){
    const corners=[];
    for(const [x,y,w,h] of s.walls) {
      corners.push([x-20,y-20],[x+w+20,y-20],[x-20,y+h+20],[x+w+20,y+h+20]);
    }
    const routes=corners.filter(([x,y])=>Math.hypot(x-me.x,y-me.y)>12&&clear(s,me.x,me.y,x,y,15));
    let best, bestCost=Infinity;
    for(const [x,y] of routes){
      const cost=Math.hypot(x-me.x,y-me.y)+Math.hypot(x-enemy.x,y-enemy.y)+
        (clear(s,x,y,enemy.x,enemy.y,15)?0:180);
      if(cost<bestCost){best=[x,y];bestCost=cost;}
    }
    route=best||null;routeAt=s.tick;
    if(best) want=Math.atan2(best[1]-me.y,best[0]-me.x);
  }
  for(const offset of [0,.55,-.55,1.1,-1.1,1.65,-1.65,Math.PI]){
    const a=want+offset;
    if(clear(s,me.x,me.y,me.x+Math.cos(a)*22,me.y+Math.sin(a)*22,14)){want=a;break;}
  }
  const turn=delta(want,me.heading);
  return {move:Math.abs(turn)<.75?1:0,turn:turn/.17,aim,fire:!!seen&&Math.abs(delta(aim,me.aim))<.2};
}
`
}));
