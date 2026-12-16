"""Count and optionally export the retained rows from the exact previous queue."""
import hashlib
from pathlib import Path
from collections import Counter
import sys
if not __debug__: raise RuntimeError("Enable assertions")
source=Path(__file__).resolve().parents[1]/"sieve"/"remaining.g6"
raw=source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="c92c5e8b78d52d37f1fd5d0d978d65433ab68a8f38c1a4dc540f5f503873e29b"
def degrees(g):
    assert len(g)==33 and g[0]==83 and all(63<=x<=126 for x in g[1:]) and ((g[-1]-63)&3)==0
    d=[0]*20
    k=0
    for j in range(1,20):
        for i in range(j):
            x=((g[1+k//6]-63)>>(5-k%6))&1
            d[i]+=x
            d[j]+=x
            k+=1
    assert min(d)>=4 and max(d)<=7 and sum(d)==108
    return d

def summary(limit,dest=None):
    rows=raw.splitlines()
    assert len(rows)==91536 and len(set(rows))==len(rows)
    counts=Counter()
    kept=[]
    for row in rows:
        d=degrees(row)
        v=d.count(4)+d.count(7)
        if v>limit: continue
        kept.append(row)
        counts[d.count(7)]+=1
    assert rows[34559] in kept
    print("V <=",limit,"retained",len(kept),"removed",len(rows)-len(kept))
    print("Hulls by number of degree-seven vertices",dict(sorted(counts.items())))
    print("Candidate at new one-based line",kept.index(rows[34559])+1)
    reduced=b"".join(row+b"\n" for row in kept)
    print("Retained graph6 SHA256", hashlib.sha256(reduced).hexdigest())
    if dest is not None:
        assert dest.resolve()!=source.resolve()
        dest.write_bytes(reduced)

if __name__=="__main__":
    summary(5,Path(sys.argv[1]) if len(sys.argv)>1 else None)
