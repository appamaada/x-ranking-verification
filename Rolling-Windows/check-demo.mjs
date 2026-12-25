import {readFileSync} from "node:fs";
import {runInNewContext} from "node:vm";
import assert from "node:assert/strict";
const html=readFileSync(new URL("./Rolling-Windows.html",import.meta.url),"utf8");
const fields=new Map(Array.from(html.matchAll(/\bid="([^"]+)"/g),s=>[s[1],{setAttribute(k,v){this[k]=v}}]));
const get=id=>fields.get(id);
const buttons=Array.from(html.matchAll(/data-value="(\d+)"/g),m=>({dataset:{value:m[1]},setAttribute(k,v){this[k]=v}}));
get('cap').value=10;get('len').value=35;get('start').value=5;
const ctx={document:{getElementById:get,querySelectorAll:()=>buttons}};
runInNewContext(html.match(/<script>([\s\S]*?)<\/script>/)[1],ctx);
for (let b=0;b<=53;b++){
 get('cap').value=b;get('cap').oninput();
 const exp=b<6?[0,0,0,1,38]:b<10?[120,72,126,1,38]:b<43?[656,576,662,11,48]:[920,840,926,19,56];
 assert.deepEqual(['gain','share','hhi','gap','clean'].map(k=>parseInt(get(k).textContent,10)),exp);
 assert.equal(get('harm').textContent,0);
 assert.equal(get('sample').disabled,b<6);
}
for (const el of buttons){
 el.onclick(); assert.equal(get('cap').value,el.dataset.value);
 if(!get('sample').disabled){get('sample').onclick();assert.match(get('strip').innerHTML,/good on/)}
 for(let l=1;l<=105;l++){
  get('len').value=l;
  for(let i=1;i<=106-l;i++){
    get('start').value=i;get('len').oninput();
    assert.equal(get('start').max,106-l);
    assert.equal(get('range').textContent,i+' – '+(i+l-1));
    assert(!/NaN|undefined/.test(get('metrics').innerHTML));
    assert.equal((get('strip').innerHTML.match(/<span/g)||[]).length,106-l);
  }
 }
}
console.log("Demo passed all 54 slider budgets and each of 5,565 windows in each of 4 plans.");
