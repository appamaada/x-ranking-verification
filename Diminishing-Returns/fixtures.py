"""Generate small exact cross-checks for the Lean enumeration and flow implementation."""
from itertools import product
from pathlib import Path
from sys import argv
from optimizer import rank, Tweet

def fixtures():
    for shape in [
            [(0,0),(1,0),(1,1),(2,1),(2,2),(0,2)],
            [(1,0),(0,1),(0,0),(1,1),(0,0)]]:
        for k in range(1,len(set(t for _,t in shape)) + 1):
            for scores in product(range(3),repeat=len(shape)):
                yield k, [Tweet(i,a,t,scores[i]) for i,(a,t) in enumerate(shape)]
    for y in range(24,49):
        yield 2,[Tweet(0,0,1,56),Tweet(1,1,1,45),Tweet(2,0,2,y)]

if __name__ == '__main__':
    d=Path(argv[1])
    with (d/'in').open('w') as inp, (d/'expected').open('w') as out:
        for cap,pool in fixtures():
            print(cap,*(q for t in pool for q in (t.author,t.thread,t.score)),file=inp)
            r=rank(pool,cap)
            print(f"{r.utility.numerator}/{r.utility.denominator}",(1<<len(pool))-1-r.bits,
                  ','.join(str(t.id) for t in r.page),file=out)
