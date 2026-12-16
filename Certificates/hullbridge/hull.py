"""Symmetric proposal for the 20-point triangulation, survey order."""
from config import *
import sys
a,l,b,h=map(Q,('.425','.273608','.778','.798'))
he={p for p,v in cent.items() if v>Q('.4')}
link=lambda v:{j if i==v else i for i,j in he if v==i or v==j}
def hullbox(rad=2000):
    rad=Q(rad,1000)
    B=[]
    for ij in pairs:
        i,j=ij
        common=link(i)&link(j)
        c=len(common)
        if ij in he:lo,hi=l,b
        elif not c:lo,hi=Q(-1),Q('.19')
        else:
            lo=2*c*l*l/(1+(c-1)*b)-1
            hi=Q('.455') if any(tuple(sorted(k)) in he for k in itertools.combinations(common,2)) else a
        B.append((max(lo,cent[ij]-rad),min(hi,cent[ij]+rad)))
    return B
def support(t):
    return all(ij in he for ij in itertools.combinations(t,2))
def R():
    k=2*h*h/(1-h*h)
    p={'0,0,0':1-k, '1,1,1':2+k}
    for i in range(3):
        vec=lambda j,c:','.join(str(j if z==i else c) for z in range(3))
        p[vec(1,0)]=k;p[vec(0,1)]=-k;p[vec(2,0)]=-1
    return {e:str(v) for e,v in p.items()}
