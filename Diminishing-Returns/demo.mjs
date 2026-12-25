import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
import {runInNewContext} from "node:vm";

// Simulate controls without a browser. The UI contains no third-party code.
const html=readFileSync(new URL("./Diminishing-Returns.html",import.meta.url),"utf8");
const elt=()=>({dataset:{},setAttribute(k,v){this[k]=v},addEventListener(k,f){this[k]=f}});
const ids=new Map(Array.from(html.matchAll(/\bid="([^"]+)"/g),m=>[m[1],elt()]));
ids.get("slider").value="24";
const buttons=Array.from(html.matchAll(/<button data-v="(\d+)"/g),m=>({...elt(),dataset:{v:m[1]}}));
const document={getElementById:k=>ids.get(k),querySelectorAll:s=>{assert.equal(s,"button");return buttons}};
runInNewContext(html.match(/<script>([\s\S]*?)<\/script>/)[1],{document});
function check(i) {
  const b=56+5*i/8, a=45+i;
  assert.equal(+ids.get("y").textContent,i);
  assert.equal(+ids.get("ys").textContent,i);
  assert.equal(+ids.get("both").textContent,b);
  assert.equal(+ids.get("split").textContent,a);
  assert(!ids.get("chart").innerHTML.includes("NaN"));
  assert.equal(ids.get("chart").innerHTML.match(/<circle/g).length,2);
  const rows=Array.from(ids.get("results").innerHTML.matchAll(/<tr>(.*?)<\/tr>/g),r=>
    Array.from(r[1].matchAll(/<td>(.*?)<\/td>/g),m=>m[1]));
  const show=split=>[split?"Ada":"Sacha",String(split?i:56),String(split?a:b)];
  assert.deepEqual(rows.map(r=>r.slice(1)),[show(i/0.75>56),show(a>b),show(false)]);
  for(const btn of buttons)assert.equal(btn["aria-pressed"],String(+btn.dataset.v===i));
}
check(24);
for(let i=24;i<=48;i++){ids.get("slider").value=i;ids.get("slider").input();check(i)}
assert.equal(buttons.length,3);
for(const btn of buttons){btn.click();check(+btn.dataset.v)}
console.log("Demo passed all 25 slider states and three presets with simulated browser controls.");
