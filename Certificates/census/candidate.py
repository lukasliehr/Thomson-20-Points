"""Find the exact triangulated candidate in the queue, with a verified permutation."""
from pathlib import Path
from itertools import combinations
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'local'))
from check import A,M,n,root,pairs,dot
if not __debug__: raise RuntimeError('Assertions required')
def graph(data):
    assert len(data)==33 and data[0]==83 and all(63<=b<=126 for b in data[1:]) and (data[-1]-63)%4==0
    adj=[0]*20
    k=0
    for j in range(20):
        for i in range(j):
            if (data[1+k//6]-63)>>(5-k%6)&1:
                adj[i]|=1<<j
                adj[j]|=1<<i
            k+=1
    return adj
def canonical():
    x=root()
    a=[0]*n
    for i,j in pairs:
        t=dot(x[i],x[j])
        if t>A('.40'):a[i]|=1<<j;a[j]|=1<<i
        else:assert t<A('.343')
    assert sum(u.bit_count() for u in a)==108
    faces=0
    for i,j,k in combinations(range(n),3):
        if not (a[i]>>j&1 and a[i]>>k&1 and a[j]>>k&1):continue
        # The plane has equation y.v=1. Verify that every other vertex lies strictly below it.
        v=M([x[i],x[j],x[k]]).inv()*M([[1],[1],[1]])
        assert sum(z[0]*z[0] for z in v.tolist())*A('.839')**2<1
        assert all(sum(x[l][r]*v[r,0] for r in range(3))<1 for l in range(n) if l not in (i,j,k))
        faces+=1
    assert faces==36
    return a
def maps(g,h):
    d=[v.bit_count() for v in g]
    c=[v.bit_count() for v in h]
    if sorted(c)!=sorted(d):return []
    order=[]
    while len(order)<20:
        sel=max((k for k in range(20) if k not in order),key=lambda u:(sum(g[u]>>v&1 for v in order),d[u]))
        order.append(sel)
    p=[-1]*20
    def rec(k):
        if k==20:
            assert sorted(p)==list(range(20)) and all((g[i]>>j&1)==(h[p[i]]>>p[j]&1) for i,j in pairs)
            yield p[:]
        else:
            i=order[k]
            for j in range(20):
                if j in p or c[j]!=d[i]:continue
                if all((g[i]>>l&1)==(h[j]>>p[l]&1) for l in order[:k]):
                    p[i]=j
                    yield from rec(k+1)
                    p[i]=-1
    return list(rec(0))
if __name__=='__main__':
    target=canonical()
    rows=(Path(__file__).resolve().parents[1]/'sieve'/'queue7.g6').read_bytes().splitlines()
    assert len(rows)==len(set(rows))==91553
    found=0
    for idx,row in enumerate(rows):
        p=maps(target,graph(row))
        if p:
            print("Queue line (one-based)",idx+1,row.decode('ascii'))
            print("Candidate to queue labels (zero-based)",p[0])
            assert len(p)==12
            found+=1
    assert found==1
    print("PASS 36 strict supporting triangles and one queue match with 12 isomorphisms")
