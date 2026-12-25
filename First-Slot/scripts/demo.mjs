// Test the same scoring functions the offline demo runs. No package dependencies.
import { readFileSync } from 'node:fs';
import { strict as assert } from 'node:assert';
import { runInNewContext, Script } from 'node:vm';
const html = readFileSync(new URL('../First-Slot.html', import.meta.url), 'utf8');
const source = html.split('<script>')[1].split('</script>')[0];
new Script(source);
const core = source.slice(source.indexOf("const ids="),source.indexOf("const token="));
const {score, rank, four, number} = runInNewContext(core + "\n({score,rank,four,number})");
const pairs = [['A','B',6.75,5],['B','C',8,7],['C','A',7,6.75]];
for (const [win,lose,s,t] of pairs) {
  for (const pool of [[win,lose],[lose,win]]) {
    const [x,y] = score(pool);
    assert.deepEqual([x.id,y.id,x.points,y.points],[win,lose,s*640,t*640]);
  }
}
let count = 0;
const rules=['published','full','swap'];
for (const mode of rules) for (let a = 60; a<=120; ++a) {
  const replyFirst = mode==='published' ? a>=80 : a*3>=320;
  const expected = {
    A: a*3*(replyFirst ? 16 : 10),
    B: 80*4*(replyFirst ? 10 : 16),
    C: 70*4*16,
  };
  // Input position is a fixed field even when enumerating the records differently.
  for (const order of ['ABC','ACB','BAC','BCA','CAB','CBA']) {
    const rows = score([...order],a,mode);
    assert.equal(rows.length,3);
    for (const x of rows) assert.equal(x.points,expected[x.id]);
    assert.equal(rows[0].points,Math.max(...Object.values(expected)));
    count++;
  }
}
for(const mode of rules) {
  const rows=rank(four,mode);
  const expected=mode==='full'?
    [['D',10],['B',5],['C',4.5],['A',2.953125]]:
    [['D',10],['C',4.5],['A',4.21875],['B',3.5]];
  assert.deepEqual(Array.from(rows,x=>[x.id,Number(number(x.points))]),expected);
}
// Slots go to exactly the indicated records. Sort after scoring is immaterial.
const order=(bases,factors,mode='swap')=>{
  const rows=bases.map((base,index)=>({index,author:'S',base,factor:factors[index]}));
  return rank(rows,mode).sort((a,b)=>b.div-a.div).map(r=>r.index).join('');
};
// Adjusted leader strictly higher, tied challengers. Earlier input wins.
assert.equal(order([100,80,80],[3,4,4]),'102');
// First and third exchange. Second stays in its original slot.
assert.equal(order([100,90,80],[3,3,4]),'210');
assert.equal(order([100,90,80],[3,3,4],'full'),'201');
// An adjusted tie cannot unseat the published winner, even if it is later.
assert.equal(order([75,100],[4,3]),'10');
assert.equal(order([75,100],[4,3],'full'),'01');
console.log('Demo verified in 6 duels, '+count+' three-post configurations, 3 four-post comparisons and 5 tie or swap checks.');
