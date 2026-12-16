"""Small rational inequalities used in the hull and crossed-edge arguments."""
from fractions import Fraction as Q
from math import isqrt
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

h, b, lo, mean = map(lambda i: Q(i,1000), (798,778,690,749))
assert 2*h*h-1 == Q(273608,10**6)
assert lo > h*h
def cos2(p):
    return h*h/(1-h*h)*(1-p)/(1+p)

# alpha_i <= alpha(b), and alpha_i >= pi - 2*alpha(b).
assert 0 < cos2(b) < cos2(lo) < Q(1,2)
assert (1-2*cos2(b))**2 < cos2(lo)
def floor_sqrt(x):
    scale=10**10
    return Q(isqrt((x.numerator*scale**2)//x.denominator),scale)

# Lower secant for c(p) = cos(alpha(p)) on [lo,b].
left= floor_sqrt(cos2(lo))
right=floor_sqrt(cos2(b))
assert left>right
assert (b-mean)*left+(mean-lo)*right > (b-lo)/2
print("PASS hull edge floor 0.273608 and three-neighbour mean > 0.749")

# If UV of product at least t is absent from the triangulated hull, some
# hull edge XY crosses UV with t_XY at least the following rational bound.
def crossing(t):
    p=(1+t)/2
    assert b*b<p<b and b-2*p+b*p<0
    d=(b-p)/(1-b)
    assert 0<d<1
    return 2*(p-d*d)/(1-d*d)-1
for t,r in [(425,370),(440,398),(455,425),(465,440)]:
    lower=crossing(Q(t,1000))
    assert lower>Q(r,1000)
    print("Nonedge threshold",Q(t,1000),"forces a crossing hull edge >=",lower)

# Every crossed edge has exactly one endpoint on each side of the great
# circle, and at most one label on a given side can occur in any crossing.
p0=Q(1425,2000)
D0=(b-p0)/(1-b)
d0=(b-p0)/(1-p0)
assert b*b<p0<b and b-2*p0+b*p0<0
assert d0<Q(1,3)
M=2*(1-p0)*D0
m=(p0-D0)/(1-D0)-d0*M
la,ua,slope,v=map(lambda i:Q(i,1000),(625,923,558,317))
assert m>0 and m*m>la*la*b
assert 4*(1-p0)*D0*D0 < v*v
assert b*b < ua*ua*p0 and (1-b) > slope*slope*p0
assert la<ua-slope*v
corners=[(ua,Q(0))]+[(x,y) for x in (la,ua-slope*v) for y in (-v,v)]
for x,y in corners:
    assert x*x+y*y<1
    for z,w in corners:
        residual=b-x*z-y*w
        assert residual<0 or (1-x*x-y*y)*(1-z*z-w*w)>residual**2
print("PASS every missing hull pair at 0.425 crosses exactly one edge")
