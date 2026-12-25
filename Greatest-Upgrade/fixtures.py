"""Create small reproducible score grids for the cross-language comparison."""
from itertools import product
from random import Random
from pathlib import Path
import sys

def cases3():
    yield (20, 20, 10, 0, 1, 9, 2)
    yield (20, 20, 10, 0, 4, 9, 2)
    for row in product([0,5,6,9], repeat=5):
        yield (9,9,*row)
    r = Random(737)
    for _ in range(250):
        yield tuple(r.randrange(21) for _ in range(7))

def cases4():
    yield (22,22,21,1,10,1,9,2)
    yield (22,22,21,1,10,4,9,2)
    for row in product([0,9,10,11], repeat=4):
        yield (22,22,21,1,*row)
    r = Random(848)
    for _ in range(126):
        yield tuple(r.randrange(24) for _ in range(8))

for name,source in [('three',cases3),('four',cases4)]:
    path=Path(sys.argv[1])/(name+'.in')
    with path.open('w') as f:
        for case in source():
            print(*case,file=f)
