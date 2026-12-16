"""Directed whole-hull calculation with sharp shared-edge and support multipliers."""
from pathlib import Path
import sys,json,lzma
here=Path(__file__).parent.resolve()
root=here.parent
sys.path[:0]=[str(root/'move'),str(root/'fan'),str(root/'hullbridge')]
from cuts import Restricted
from marks import c,install,orbs,Q
from compact import unpack,check16 as ck
import hull
from delaunay import sides
sys.path.insert(0,str(here))
from sharp import pick,envelope
if not __debug__:raise RuntimeError('Assertions required')
ck.use_gmpy2()
U=Q(150881568334,10**9)
def setup(idx,box="base"):
    assert idx in [34744,47496]
    T=install(idx);orbs(T)
    B=Restricted(idx)
    if box=="base":
        C,_=B.load(root/'move'/f'iter{idx}.bin',False)
    elif box=="focus":
        from focus import advanced
        C=advanced(B)
    else: raise ValueError(box)
    J=dict(zip(c.pairs,B.realbox(C),strict=True))
    assert all(l<r for l,r in J.values())
    assert len(hull.he)==54
    assert all(Q('.29605')<=J[e][0] and J[e][1]<=Q('.778') for e in hull.he)
    return J
def correct(ct,ex,J):
    # Rebuild the signed edge prices, replacing the older majorant.
    ct.delterms={}
    a=ck.Q
    one={(0,0,0):a(1)}
    for e,row in ex:
        e=tuple(e);assert e in hull.he
        V,r=ck.intmat(row,"edge")
        assert V and len(V)<=7
        P=[]
        for column in zip(*V):
            q=ck.ucheb_to_mono([a(v,2**r) for v in column])
            P=ck.uadd(P,ck.umul(q,q))
        sd=list(sides(e));assert len(sd)==2
        for t,i,E in sd:
            assert hull.support(t)
            p,u,v=[ck.linear(ct.pair[E[j]],j) for j in (i,(i+1)%3,(i+2)%3)]
            w=ck.padd(ck.padd(ck.padd(dict(one),p),u,-1),v,-1)
            q=ck.padd(dict(u),v,-1)
            k,m=pick(J[E[(i+1)%3]],J[E[(i+2)%3]])
            assert envelope(k,m)
            L=Q({95:490,84:420,68:296}[k],1000)
            assert all(J[E[o]][0]>=L for o in range(3) if o!=i)
            phi=ck.padd(ck.padd(dict(w),ck.pmul(w,w),-a(k,100)),ck.pmul(q,q),a(m,1000))
            ct.delterms.setdefault(t,[]).append(ck.pmul(phi,ck.axis_poly(P,i)))
    # Base checker subtracts R(.798). Add exactly R(.805)-R(.798) to that multiplier.
    D=lambda h:2*h*h/(1-h*h)
    diff=D(a(798,1000))-D(a(805,1000))
    for t,rows in ct.sos.items():
        for w,deg,V,r in rows:
            if w!='cut0':continue
            assert hull.support(t)
            term=ck.pscale(ck.sos_poly(deg,V,r),diff)
            for i,e in enumerate(__import__('itertools').combinations(t,2)):
                term=ck.pmul(term,ck.padd(dict(one),ck.linear(ct.pair[e],i),-1))
            ct.delterms.setdefault(t,[]).append(term)
def verify(idx,src,mark=None,box="base"):
    idx=int(idx);J=setup(idx,box)
    src=Path(src)
    raw=json.loads(lzma.decompress(src.read_bytes()))
    assert not raw.get('phase_forms')
    ct=unpack(src)
    assert ct.event==mark
    assert ct.sizes==[1]*20 and sorted(ct.edges)==c.pairs and len(ct.triples)==1140
    for e,(l,h) in J.items():
        p=ct.pair[e]
        assert not any(p['extra']) and ck.as_fraction(p['lo'])<=l<h<=ck.as_fraction(p['hi'])
    correct(ct,raw.get('edge_forms',[]),J)
    d=ck.verify(ct)
    B=ck.as_fraction(d['bound'])
    print(idx,src,mark,'bound',ck.dec_floor(B,18),'margin',ck.dec_floor(B-U,18),flush=True)
    assert B>U
    print('PASS',idx,'excludes the entire box' if mark is None else 'excludes the marked event',flush=True)
if __name__=='__main__':
    assert len(sys.argv) in (3,4)
    verify(sys.argv[1],sys.argv[2],box=sys.argv[3] if len(sys.argv)==4 else 'base')
