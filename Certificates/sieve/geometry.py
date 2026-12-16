"""Small scalar comparisons used in the deletion and flip rules."""
from fractions import Fraction as R
if not __debug__:raise RuntimeError('Assertions required')
b=R(778,1000)
p=(1+R(425,1000))/2
d=(b-p)/(1-p)
D=(b-p)/(1-b)
assert 0<d<R(1,3) and D==d/(1-d)
assert 1-2*d-3*d*d>0
assert b-4*(1-p)*D>R(438,1000)
assert R(438,1000)>R(425,1000)
print("PASS all four sides of a flipped hull diagonal have product > .438")
