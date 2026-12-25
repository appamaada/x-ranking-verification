// Run the actual score function from the standalone HTML against an
// independent closed form. The demo has no network or package dependencies.
import { readFileSync } from 'node:fs';
import { strict as assert } from 'node:assert';
import { runInNewContext } from 'node:vm';

const html = readFileSync(new URL('../Reply-Paradox.html', import.meta.url), 'utf8');
const core = html.slice(html.indexOf("const ids="),html.indexOf("const number="));
const score = runInNewContext(core + "\nscore");
const pairs = [['A','B',6.75,5],['B','C',8,7],['C','A',7,6.75]];
for (const [win,lose,s,t] of pairs) {
  for (const pool of [[win,lose],[lose,win]]) {
    const [x,y] = score(pool);
    assert.deepEqual([x.id,y.id,x.points,y.points],[win,lose,s*320,t*320]);
  }
}
let count = 0;
for (const mode of [false,true]) for (let a = 60; a<=120; ++a) {
  const replyFirst = mode ? a*3 >= 320 : a >= 80;
  const expected = {
    A: a*3*(replyFirst ? 8 : 5),
    B: 80*4*(replyFirst ? 5 : 8),
    C: 70*4*8,
  };
  for (const order of ['ABC','ACB','BAC','BCA','CAB','CBA']) {
    const rows = score([...order],a,mode);
    assert.equal(rows.length,3);
    for (const x of rows) assert.equal(x.points,expected[x.id]);
    assert.equal(rows[0].points,Math.max(...Object.values(expected)));
    count++;
  }
}
console.log("Demo scoring verified in 6 duels and " + count + " three-post configurations.");
