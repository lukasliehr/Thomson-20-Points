"""Install a labelled hull using its complete adjacency as the only graph input."""
from pathlib import Path
import sys,itertools
from fractions import Fraction as Q
root=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(root/'day'),str(root/'hullbridge'),str(root/'hullbridge/ref/reduction/day/solver')]
from maps import matches,decode
import config as c
import hull
def install(j):
    source=(root/'sieve/remaining.g6').read_bytes().splitlines()
    assert 0<j<=len(source)
    T=decode(source[j-1])
    he={e for e in c.pairs if e[1] in T[e[0]]}
    assert len(he)==54 and all(len(T[i]&T[k])==2 for i,k in he)
    gs=list(matches(T,T))
    assert gs
    hull.he.clear();hull.he.update(he)
    c.group.clear();c.group.extend(gs)
    return T
def bounds(T):
    D=[[0 if i==j else 1 if j in T[i] else 50 for j in range(20)] for i in range(20)]
    for k in range(20):
        for i in range(20):
            for j in range(20):D[i][j]=min(D[i][j],D[i][k]+D[k][j])
    out=[]
    for (i,j),(lo,hi) in zip(c.pairs,hull.hullbox(),strict=True):
        if j not in T[i]:
            C=T[i]&T[j]
            opp=any(v in T[u] for u,v in itertools.combinations(C,2))
            if opp:lo=max(lo,Q('-.726'))
            hi=min(hi,Q('.355') if not opp else Q('.365') if len(C)>=3 else Q('.447'))
            if D[i][j]>=3:hi=min(hi,Q('.025'))
            if D[i][j]>=4:hi=min(hi,Q('-.347'))
            if D[i][j]>=5:hi=min(hi,Q('-.730'))
        assert lo<hi
        out.append((lo,hi))
    return out
