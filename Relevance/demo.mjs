// Run the actual inline JS with a minimal DOM. This checks text, arithmetic,
// event handlers and output IDs, without asserting anything about CSS layout.
import { readFileSync } from 'node:fs';
import { strict as assert } from 'node:assert';
import { runInNewContext } from 'node:vm';
const page = readFileSync(new URL('./Relevance.html',import.meta.url),'utf8');
const code = page.split('<script>')[1].split('</script>')[0];
const elements = {};
for(const [_,id] of page.matchAll(/\bid="([^"]+)"/g)) {
  assert(!elements[id]);
  elements[id] = {
    style:{}, attrs:{}, offsetTop:0, querySelector(){return null;},
    setAttribute(k,v){this.attrs[k]=v;},
    stepDown(){this.value=Math.max(0,+this.value-1)},
    stepUp(){this.value=Math.min(this.max,+this.value+1)}
  };
}
for(const [id,value] of Object.entries({k:5,h:1000,side:0,step:1,ax:10,ay:10,bx:9,by:2}))
  elements[id].value=String(value);
elements.step.max=4;
const document={getElementById:id=>elements[id]};
const {cycle,pairs}=runInNewContext(code+'\n({cycle,pairs})',{document});
const el=elements;
assert.equal(el.baseSum.textContent,12);
assert.equal(el.pairSum.textContent,19);
el.before.onclick(); assert.equal(el.best.textContent,12);
el.after.onclick(); assert.equal(el.best.textContent,13);
el.ay.value=4;el.ay.oninput();assert.equal(el.pairSum.textContent,12);
el.ay.value='';el.ay.oninput();assert.match(el.outcome.textContent,/whole numbers/);
el.resetPair.onclick();assert.equal(el.pairSum.textContent,19);
let count=0;
for(const k of [2,3,5,10,35,100]) for(const h of [250,1000,1000000,1000000000])
for(const b of [0,1]) {
  el.k.value=k;el.h.value=h;el.side.value=b;el.k.onchange();
  assert.equal(+el.step.value,0);
  el.next.onclick();assert.equal(+el.step.value,1);
  el.back.onclick();assert.equal(+el.step.value,0);
  el.end.onclick();assert.equal(+el.step.value,k-1);
  for(let n=0;n<k;n++){
    const {rows,kept,alternative,changed}=cycle(k,h,b,n);
    assert.equal(new Set(rows.map(r=>r.id)).size,k);
    assert.equal(new Set(rows.map(r=>r.current)).size,k);
    assert.equal(new Set(rows.map(r=>r.other)).size,k);
    assert.equal(kept,h+(k-2)*(k-1)/2);
    assert(kept<=alternative && alternative<=k*kept);
    if(!n)assert.equal(kept,alternative);
    if(n===k-1)assert.equal(alternative,k*h-k*(k-1)/2);
    if(n){
      assert.equal(changed.rank,n);
      assert.equal(changed.newRank,n+1);
      const old=cycle(k,h,b,n-1).rows;
      assert.equal(rows.filter((r,i)=>r.alt!==old[i].alt).length,1);
      assert(changed.alt>old[n-1].alt);
    }
    el.step.value=n;el.step.oninput();
    assert.equal(el.ratio.textContent,(100*kept/alternative).toFixed(3)+'%');
    count++;
  }
}
assert.equal(count,1240);
console.error('Passed all '+count+' cycle settings, reply toggles and pair controls with a simulated DOM.');
for(let n=0;n<6561;++n) {
  const s=[0,1,2,3].map(i=>Math.floor(n/9**i)%9);
  const {order,best,base,newSum,max}=pairs(s);
  assert(base<=newSum && newSum<=max);
  console.log(order.join('')+' '+best.join(''));
}
