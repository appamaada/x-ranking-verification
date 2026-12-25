import {readFileSync} from "node:fs";
import {runInNewContext} from "node:vm";
import assert from "node:assert/strict";
const src=readFileSync(new URL("./Six-Measures.html",import.meta.url),"utf8");
const fields=new Map(Array.from(src.matchAll(/\bid="([^"]+)"/g),s=>[s[1],{setAttribute(k,v){this[k]=v}}]));
const get=id=>fields.get(id);
get('lock').checked=true;
const context={document:{getElementById:get}};
runInNewContext(src.match(/<script>([\s\S]*?)<\/script>/)[1],context);
for (const m of [1,0]) for (const lock of [true,false]){
  get(m?'clear':'ties').onclick();
  get('lock').checked=lock;
  get('lock').onchange();
  const data=context.solve(m,lock);
  const a=context.stats(data.x),b=context.stats(data.y);
  assert.equal(data.n,m?72:144); assert.equal(data.g,m&&lock?0:1);
  assert.equal(data.x.map(t=>t.id).join(), '101,102,202');
  assert.equal(data.y.map(t=>t.id).join(), '101,201,303');
  assert.deepEqual([a.q,a.u,a.x,b.q,b.u,b.x],m?[232.5,206.25,180.9375,253,253,177.0625]:[165.125,154.296875,131.09375,200,200,131.09375]);
  assert.equal(get("status").className,data.g?'status':'status hold');
  assert.match(get('pages').innerHTML,/Carol/);
  assert(!/NaN|undefined/.test(get('metrics').innerHTML));
}
console.log("Passed both examples with the rank lock enabled and disabled.");
