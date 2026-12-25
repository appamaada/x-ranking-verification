"""Public historical sample, using one vote per participant-wave with a complete prefix.
Usage: python3 pilot.py path/to/figshare-59841197.zip. Requires pandas.
This never prints author codes, tweet IDs, participant codes or survey answers.
"""
from collections import Counter
import csv
from itertools import combinations
from pathlib import Path
import sys
from feeds import read_feeds, spacing_moves

def edges(seq):
    return sum(a==b for a,b in zip(seq,seq[1:]))

def checks(seq):
    """Metrics for prefixes of length 1 through n, before any move."""
    out=[]
    c=Counter()
    peak=squares=adjacent=0
    for i,x in enumerate(seq):
        adjacent+=int(i>0 and seq[i-1]==x)
        squares+=2*c[x]+1
        c[x]+=1
        peak=max(peak,c[x])
        out.append((peak,squares,adjacent))
    return out

def strict_swap(a):
    """Look for one swap of two later appearances of different authors.
    Do not pass another post by either author. Keep the two boundaries fixed.
    First appearances, all per-author tweet orders and all author sets by
    prefix are then unchanged. Reject any increase in a prefix's HHI,
    largest share, or count of repeated-author adjacent pairs.
    """
    if not edges(a): return False
    old=checks(a)
    later=[i for i in range(1,len(a)-1) if a[i] in a[:i]]
    for i,j in combinations(later,2):
        if a[i]==a[j] or a[i] in a[i+1:j] or a[j] in a[i+1:j]: continue
        b=list(a)
        b[i],b[j]=b[j],b[i]
        if edges(b)>=old[-1][2]: continue
        new=checks(b)
        if any(c>d for current,prev in zip(new,old) for c,d in zip(current,prev)): continue
        # Independently validate the author subsequences by original post positions.
        ids=list(range(len(a)))
        ids[i],ids[j]=ids[j],ids[i]
        assert [a[k] for k in ids]==b
        for author in set(a):
            assert b.index(author)==a.index(author)
            assert [k for k in ids if a[k]==author]==[k for k,u in enumerate(a) if u==author]
        assert a[0]==b[0] and a[-1]==b[-1]
        return True
    return False

def summarize(feeds,k,wave=None):
    rows=[(pid,[r[i] for i in range(1,k+1)]) for (pid,w),r in feeds.items()
          if (wave is None or wave==w) and all(j in r for j in range(1,k+1))]
    total=len(rows)
    adj=upper=local=swap=0
    for _,a in rows:
        if not edges(a): continue
        adj+=1
        # A repeat plus a spare rank before the last first appearance.
        # They need not occur at the same spot.
        if max(a.index(x)+1 for x in set(a))>len(set(a)): upper+=1
        local+=int(any(True for i in spacing_moves(a)))
        swap+=int(strict_swap(a))
    return [k,wave or 'both',len({u for u,_ in rows}),total,adj,upper,local,swap]

if __name__=='__main__':
    assert strict_swap(list("ABBAC")) and not strict_swap(list("ABBA"))
    assert not strict_swap(list("AABCD"))
    feeds=read_feeds(Path(sys.argv[1]))
    assert (sum(map(len,feeds.values())),len(feeds),len({i for i,w in feeds}))==(133826,1356,922)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['first_rows','wave','participants','snapshots','any_adjacent_repeat',
                  'all_six_upper_count','local_spacing_lean_count','boundary_safe_swap_count'])
    for k in [3,10,35]: out.writerow(summarize(feeds,k))
    for w in [1,2]: out.writerow(summarize(feeds,35,w))
