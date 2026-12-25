"""Exact page values, author shares and repeats on the two examples."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from optimizer import rank, Tweet


def stats(page):
    counts=Counter(t.author for t in page)
    shares=[F(n,len(page)) for n in counts.values()]
    return len(counts),max(shares),sum(s*s for s in shares),sum(
        a.author==b.author for a,b in zip(page,page[1:]))


def loss_guard():
    # Standalone scores, after the 3/4 reply adjustment.
    cases=[(24,36),(45,30),(45,36),(51,36)]
    baseline=[0,2,3,3]  # Verified by the scorer replay and Relative.baseline.
    def scores(y,z):
        return [103,56+F(5,8)*y,101,54+y,47+F(5,8)*z,z+y]
    def shown_s(p):
        return p in (0,1,3,5)
    def shown_d(p):
        return p in (0,2,4,5)
    def best(i,p):
        return 56 if p in (0,1) else cases[i][0] if p in (3,5) else 0
    values=[scores(*c) for c in cases]
    opt=[rank([Tweet(100,1,100,56),Tweet(402,2,100,54),
               Tweet(403,3,100,z),Tweet(300,3,300,47),Tweet(401,1,300,y)],2)
         for y,z in cases]
    assert [r.utility for r in opt]==[103,103,103,105]
    forced=set()
    for assignment in product(range(6),repeat=4):
        p,q,m,t=assignment
        if any(values[i][p_] < values[i][baseline[i]] for i,p_ in enumerate(assignment)):
            continue
        if (shown_s(p) and not shown_s(m)) or (shown_d(q) and not shown_d(m)):
            continue
        if shown_s(m) and not shown_s(t):
            continue
        forced.add((best(2,m),best(3,t)))
    assert forced=={(56,51)}
    print('All 1296 assignment combinations checked. Forced best for Sacha 56 to 51, X 45 to 51.')


def contrast():
    original,ada,y,c=Tweet(100,1,100,56),Tweet(402,2,100,36),Tweet(401,1,50,45),Tweet(200,0,200,72)
    for prefix in [(),(c,)]:
        k=len(prefix)+2
        old=prefix+(y,ada)
        solution=rank(prefix+(original,ada,y),k)
        assert solution.page==prefix+(original,y)
        prev=sum(t.score for t in old)
        assert solution.utility-prev==F(25,8)
        print(f'{k} slots. X {prev} vs optimized {float(solution.utility)}.')
        for page in [old,solution.page]:
            unique,share,hhi,repeats=stats(page)
            print(f'  {[t.id for t in page]} authors {unique}, max share {share}, HHI {hhi}, adjacent repeats {repeats}')
    assert stats((c,y,ada))==(3,F(1,3),F(1,3),0)
    assert stats(solution.page)==(2,F(2,3),F(5,9),1)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    loss_guard()
    contrast()
