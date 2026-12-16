"""Match the target hull record and verify the orbit reduction for signed cuts."""
from hull import *
from pathlib import Path
import importlib.util
if not __debug__: raise RuntimeError("Enable assertions for orbit coverage")

def match():
    src=case.parent/'sieve'
    spec=importlib.util.spec_from_file_location('sieve_domains',src/'domains.py')
    domains=importlib.util.module_from_spec(spec);spec.loader.exec_module(domains)
    with (src/'remaining.g6').open('rb') as f:
        f.seek(34*(34560-1));G=domains.extract(f.read(33))
    p=[0,17,13,18,12,2,3,11,9,4,19,15,10,1,8,5,16,14,7,6]
    assert sorted(p)==list(range(20))
    B=hullbox()
    for (i,j),(lo,hi) in zip(pairs,B,strict=True):
        k=domains.pair(p[i],p[j])
        assert (k in G["hull_edges"])==((i,j) in he)
        assert tuple(map(Q,G['product_intervals'][k]))==(lo,hi)
    assert (case/'reference.txt').read_bytes()==(case.parent/'local/reference.txt').read_bytes()
    print("PASS. Line 34560, 54 edges, 190 intervals, same normalized integer reference.")

def moves():
    assert len(group)==12
    move=lambda e,p:tuple(sorted(p[i] for i in e))
    for p in group:
        assert sorted(p)==list(range(20))
        for e in pairs:assert cent[e]==cent[move(e,p)]
    for o in orbits:
        e=tuple(o['pair'])
        assert {move(e,p) for p in group}==set(map(tuple,o['entries']))
        assert all(any(move(tuple(k),p)==e for p in group) for k in o['entries'])
    return move

def branches(width,threshold=None,exclude=()):
    move=moves()
    init=dict(zip(pairs,hullbox()))
    if isinstance(threshold,tuple):
        rad=threshold[0]
        final={e:(max(lo,cent[e]-rad),min(hi,cent[e]+rad)) if cent[e]>a else (lo,hi) for e,(lo,hi) in init.items()}
    elif threshold is None:
        final=dict(zip(pairs,hullbox(width)))
    else:
        final={e:(max(threshold,lo),hi) if cent[e]>a else (lo,hi) for e,(lo,hi) in init.items()}
    todo={(e,axis) for e in pairs for axis in (0,1) if init[e][axis]!=final[e][axis]}
    print("Signed violations",len(todo))
    result=[]
    for i,o in enumerate(orbits):
        e=tuple(o['pair']);images={move(e,g) for g in group}
        for axis in (0,1):
            if (e,axis) not in todo:continue
            for z in images:
                assert final[e][axis]==final[z][axis]
                todo.remove((z,axis))
            if i not in exclude:
                result.append((i,e,"<=" if not axis else ">=",str(final[e][axis]),len(images)))
    assert not todo
    print("PASS. Permutations cover the residual by",len(result),"representative inequalities.")
    for x in result:print(*x)

if __name__=="__main__":
    match();branches(200)
