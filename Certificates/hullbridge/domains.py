"""Larger boxes conditioned on maintained strong hull edges."""
from hull import *
def conditional(mode):
    if mode=='marked21':
        T25=set(map(tuple,orbits[25]['entries']))
        T21=set(map(tuple,orbits[21]['entries']))
        return [(max(lo,Q('.535')) if e in T25 else max(lo,Q('.50')) if e in T21 else lo,hi) for (lo,hi),e in zip(hullbox(),pairs)]
    if mode=='marked25':
        edges=set(map(tuple,orbits[25]['entries']))
        return [(max(lo,Q('.5')) if e in edges else lo,hi) for (lo,hi),e in zip(hullbox(),pairs)]
    if mode=='bridge':
        J=conditional('firm'); r=Q('.31')
        return [(max(lo,u-r),min(hi,u+r)) for (lo,hi),u in zip(J,centers)]
    S={e for e in he if cent[e]>Q('.425')}
    if mode in ('stable','firm','band','thin'):
        K=S
    elif mode=='poles':
        K={e for e in S if set(e)&{4,13}}
    else: raise ValueError(mode)
    flip={tuple(sorted(link(i)&link(j))) for i,j in he-K}
    M=flip|he
    ans=[]
    for ij,(lo,hi) in zip(pairs,hullbox()):
        i,j=ij
        if ij in K:lo=max(lo,Q('.5') if mode=='firm' else a)
        if mode in ('band','thin') and ij in K:
            rad=Q('.105') if mode=='band' else Q('.067')
            lo,hi=max(lo,cent[ij]-rad),min(hi,cent[ij]+rad)
        if ij not in M:hi=min(hi,a)
        shared=lambda Z:sum(tuple(sorted((u,i))) in Z and tuple(sorted((u,j))) in Z for u in range(20))
        c=shared(K)
        if c:lo=max(lo,2*c*a*a/(1+(c-1)*b)-1)
        if mode in ("band","thin") and c:
            rad=Q(".105") if mode=="band" else Q(".067")
            s=sum(cent[tuple(sorted((u,i)))]+cent[tuple(sorted((u,j)))]-2*rad for u in range(20) if tuple(sorted((u,i))) in K and tuple(sorted((u,j))) in K)
            lo=max(lo,s*s/(2*c*(1+(c-1)*b))-1)
        if not shared(M):hi=min(hi,Q('.025'))
        assert lo<hi
        ans.append((lo,hi))
    return ans
