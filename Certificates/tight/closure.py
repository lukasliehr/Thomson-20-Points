"""Verify the marked candidate-hull witnesses and their logical order."""
import os
from multiprocessing import get_context
from checktight import verify
from shrink import *
from cover import match,moves
from bridge import bridge
if not __debug__:raise RuntimeError('Assertions required')
# Witness, box, marked orbit, mark in thousandths, derived strict bound in thousandths.
chain=[
 ('T24', -1,24,460,502),
 ('V23', -9,23,490,520),
 ('V22', -5,22,435,452),
 ('Z23',-11,23,560,567),
 ('Z24',-11,24,550,580),
 ('Z25',-11,25,585,613),
 ('A22',-16,22,500,525),
 ('B42',-21,20,425,432),
 ('C20',-22,20,450,466),
]
def bound(entry):
    name,mode,orb,mark,floor=entry
    t=verify(name+'.xz',mode,orb,mark)
    assert t>=floor
    return t
def check_chain():
    match();moves()
    contacts={p for p in he if cent[p]>a}
    assert len(contacts)==51 and all(tuple(e) in contacts for j in range(20,26) for e in orbits[j]['entries'])
    # These are the earlier two cardinality implications checked by base.sh.
    floor={25:535,21:504}
    def conditions(mode):
        # Reconstruct the working box from the derived edge bounds.
        zz={e:l for e in he}
        for j,k in floor.items():
            for e in orbits[j]['entries']:
                e=tuple(e)
                zz[e]=max(zz[e],Q(k,1000))
        D=stage(mode)
        for e,(lo,hi) in zip(pairs,D,strict=True):
            if e in he:assert lo<=zz[e] and hi==b
        # The nonedge implications of stage() use only the lower bounds from
        # this same stage and the previously checked polar and gap theorems.
        return zz
    for name,mode,j,m,k in chain:
        zz=conditions(mode)
        assert all(zz[tuple(e)]<Q(m,1000) for e in orbits[j]['entries'])
        floor[j]=max(floor.get(j,0),k)
        print('dependency PASS',name,mode,'gives',j,'>',k,'/1000')
    z=conditions(-19)
    assert all(z[e]>=Q('.450') for e in contacts)
    assert all(z[e]>=Q('.466') for e in contacts)
    print('PASS all 51 products are above .466 and the A45 box applies')
if __name__=='__main__':
    check_chain()
    n=int(os.environ.get('MARK_WORKERS','3'))
    assert 1<=n<=12
    if n==1:list(map(bound,chain))
    else:
        with get_context('fork').Pool(n) as pool:pool.map(bound,chain,chunksize=1)
    bridge(verify('A45.xz',-19),Q('.2'))
    print('PASS the entire nominal hull reduces to R8c and local uniqueness')
