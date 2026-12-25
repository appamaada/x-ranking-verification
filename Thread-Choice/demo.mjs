// Run with Node. The script tests the same JavaScript served in the offline HTML.
import { readFileSync } from 'node:fs';
import { strict as assert } from 'node:assert';
import { runInNewContext } from 'node:vm';
const page = readFileSync(new URL('./Thread-Choice.html',import.meta.url),'utf8');
const code = page.split('<script>')[1].split('</script>')[0];
const model = runInNewContext(code.split('// MODEL END')[0] + '\n({T,rankInput,countInput,choice,priorRule,num})');
const { T,rankInput,countInput,choice,priorRule,num } = model;
const show = feed => Array.from(feed.kept,t=>[t.id,Number(num(t.points))]);
const ids = feed => Array.from(feed.kept,t=>t.id);
function* permutations(xs) {
    if (!xs.length) yield [];
    for (let i=0;i<xs.length;++i) {
        for (const tail of permutations(xs.filter((_,j)=>i!==j))) yield [xs[i],...tail];
    }
}
let samples=0;
for(let x=90;x<=130;x++) {
    for(const items of permutations(rankInput(x))) {
        const first=priorRule(items,true,3);
        assert.deepEqual(ids(first),x<=106?[200,100,300]:x<=120?[200,300,100]:[401,300,100]);
        assert.equal(first.ranked.find(t=>t.id===401).points, x*(x<=106?15:24));
        assert.equal(first.ranked.find(t=>t.id===100).points, (x<=106?8:5)*320);
        assert.deepEqual(show(choice(items,3)),[[200,9],[100,8],[300,7]]);
        samples++;
    }
}
for(const items of permutations(countInput())) {
    assert.deepEqual(show(priorRule(items,false,2)),[[401,6.75],[402,5.25]]);
    assert.deepEqual(show(priorRule(items,true,2)),[[100,8],[401,4.21875]]);
    assert.deepEqual(show(choice(items,2)),[[401,6.75],[402,5.25]]);
    assert.deepEqual(show(priorRule(items,false,1)),[[401,6.75]]);
    assert.deepEqual(show(priorRule(items,true,1)),[[100,8]]);
    assert.deepEqual(show(choice(items,1)),[[100,8]]);
}
assert.deepEqual(ids(choice([],0)),[]);
assert.deepEqual(ids(choice([T(9,'X',1,20,false),T(1,'X',1,20,false)],1)),[1]);
// Exercise the actual rendering functions and their control event handlers
// with a small DOM stand-in. This does not test browser layout.
function element(dataset={}) {
    return {dataset, events:{}, attrs:{},
        setAttribute(k,v) {this.attrs[k]=v;},
        addEventListener(k,f) {this.events[k]=f;}
    };
}
const nodes=Object.fromEntries(Array.from(page.matchAll(/\bid="([^"]+)"/g),m=>[m[1],element()]));
nodes.slider.value='11';
const buttons={};
for(const key of ['reply','limit']){
    buttons['[data-'+key+']']=Array.from(page.matchAll(new RegExp('data-'+key+'="([0-9]+)"','g')),m=>element({[key]:m[1]}));
}
const document={getElementById:id=>nodes[id],querySelectorAll:s=>buttons[s]};
runInNewContext(code,{document});
for(const button of buttons['[data-reply]']){
    button.events.click();
    assert.equal(button.attrs['aria-pressed'],'true');
    const value=button.dataset.reply;
    assert.equal(nodes.value.textContent,value);
    assert.ok(nodes.rankboard.innerHTML.includes(({10:'2nd',11:'3rd',13:'1st'})[value]));
    assert.ok(nodes.tweets.innerHTML.includes('Thread 1'));
}
for(const button of buttons['[data-limit]']){
    button.events.click();
    assert.equal(button.attrs['aria-pressed'],'true');
    const n=Number(button.dataset.limit);
    assert.equal(nodes.counts.innerHTML.split('class="scoreline ').length-1,n*3);
    assert.ok(nodes.why.textContent.includes(n===1?'Only one place':'Two places'));
}
nodes.slider.value='12';
nodes.slider.events.input();
assert.ok(nodes.ranknote.textContent.includes('tie-break'));
console.log('PASS · '+samples+' rank cases, six input permutations at both feed limits, tie cases and all controls via a DOM stand-in.');
