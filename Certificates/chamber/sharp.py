"""A quadratic majorant of (1-p) times the signed chord cosine."""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
def pick(A,B):
    lo=min(A[0],B[0])
    if lo>.49:return 95,48
    if lo>.42:return 84,52
    return 68,56
@lru_cache(None)
def envelope(c0,d0):
    c=Q(c0,100);d=Q(d0,1000)
    L={(95,48):490,(84,52):420,(68,56):296}[c0,d0]
    # q=|x-y|. A=2-x-y and N=sqrt(A^2-q^2). N(A+N)^2(1-cN)
    # is log-concave in N for q fixed. Check both endpoints.
    assert c*Q(2000-2*L,1000)<1
    for i in range(778-L):
        for amin,amax,nmin,nmax in [
            (444+i,445+i,444*(444+2*i),444*(446+2*i)),
            (1999-2*L-i,2000-2*L-i,(2000-2*L)*(1998-2*L-2*i),(2000-2*L)*(2000-2*L-2*i))]:
            n=Q(isqrt(nmin*10**12),10**9);h=Q(isqrt(nmax*10**12)+1,10**9)
            assert 4*d*n*(1-c*h)*(Q(amin,1000)+n)**2>=Q((i+1)**2,10**6),(c0,d0,i)
    return True
if __name__=='__main__':
    for w in [(95,48),(84,52),(68,56)]:print(w,envelope(*w))
