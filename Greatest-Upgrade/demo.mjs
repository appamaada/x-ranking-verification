// Exercise the exact offline code in Node. This does not test browser layout.
import { readFileSync } from 'node:fs';
import { strict as assert } from 'node:assert';
import { runInNewContext } from 'node:vm';
const page = readFileSync(new URL('./Greatest-Upgrade.html',import.meta.url),'utf8');
const code = page.split('<script>')[1].split('</script>')[0];
const elements = {};
for(const [_,id] of page.matchAll(/\bid="([^"]+)"/g)) {
  assert(!elements[id]);
  elements[id] = { attrs:{}, setAttribute(k,v){this.attrs[k]=v;} };
}
const el=id=>elements[id];
for(const [i,x] of [20,20,10,0,1,9,2].entries()) el('s'+i).value=String(x);
const {feeds}=runInNewContext(code+'\n({feeds})',{document:{getElementById:el}});
assert.match(el('desc').textContent,/32/);
assert.match(el('cards').innerHTML,/Sacha · X/);
el('after').onclick(); assert.match(el('desc').textContent,/33/);
el('s1').value='19';el('s1').oninput();assert.match(el('desc').textContent,/follow Thread Choice/);
el('s1').value='';el('s1').oninput();assert.match(el('desc').textContent,/whole numbers/);
el('before').onclick();assert.equal(el('s4').value,'1');
for (const line of readFileSync(0,'utf8').trim().split('\n')) {
  const s=line.trim().split(' ').map(Number);
  assert.equal(s.length,7);
  const out=feeds(s);
  for(const p of out) {
    assert.equal(new Set(p.map(i=>'AABBBCC'[i])).size,3);
    assert.equal(new Set(p.map(i=>'XYXYZXZ'[i])).size,3);
  }
  console.log(out.map(row=>row.join('')).join(' '));
}
