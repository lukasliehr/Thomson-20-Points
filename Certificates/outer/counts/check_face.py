"""The affine H witness uses no local hypotheses."""
from pathlib import Path
import sys
from verify import Face, Q

if not __debug__:
    raise RuntimeError("Run without -O")

exe=Path(sys.argv[1]).resolve()
face=Face("H440.json")
a,b=Q(440,1000),Q(778,1000)
assert face.n==20 and face.box==[(Q(-1),a),(a,b)] and not face.factors
m,h,v,rhs=face.checked(exe,preloss=Q(7500,10**9))
assert h<0 and v==0 and max(m*190, Q(0))+2*h<rhs
print("PASS H <= 1 at",a)

# This stronger witness requires the degree bounds and at most two common
# neighbors on an edge, supplied separately by the short-arc drawing proof.
face=Face("H425P.json")
a=Q(425,1000)
assert face.n==20 and face.box==[(Q(-1),a),(a,b)] and face.dmax==7
m,h,v,rhs=face.checked(exe,preloss=Q(160,10**9))
assert h<0 and m==v==0 and h<rhs
print("PASS H <= 0 at",a,"under the degree and edge common-neighbor bounds")
