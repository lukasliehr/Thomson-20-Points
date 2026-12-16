"""Small rational checks used in the contact-map reduction."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without -O")

a, c, b = Q(425, 1000), Q(440, 1000), Q(778, 1000)

# Radial contacts can be chosen at any threshold in [a,c].
assert 0 < a <= c < b < 1 and 3*b*b < 1 + 2*a
for p, q in product((a,b), repeat=2):
    # cos^2(angle) < cos^2(beta/2) for the *upper bound* on the cosine.
    assert (b-p*q)**2 * (2+2*a) < (1+2*a)*(1-p*p)*(1-q*q)
# c/(1+c) < (sqrt(5)-1)/4 = cos(2 pi/5).
assert (1+4*c/(1+c))**2 < 5
print("PASS emptiness and angular inequalities for", a, "through", c)

# Candidate check concerns the explicit trial, independent of stationarity.
rows=json.loads(Path("separation/p20.json").read_text())["rows"]
def dot(u,v):
    return sum(x*y for x,y in zip(u,v))
def test(i,j,q):
    u,v=rows[i],rows[j]
    return dot(u,v)>0 and dot(u,v)**2 >= q*q*dot(u,u)*dot(v,v)
def graph(q):
    return {(i,j) for i,j in combinations(range(20),2) if test(i,j,q)}
E=graph(Q(412,1000))
assert E==graph(Q(542,1000)) and len(E)==51
T=sum(all(pair in E for pair in combinations(triple,2)) for triple in combinations(range(20),3))
degree=Counter(Counter(v for e in E for v in e).values())
assert T==30 and degree=={5:18,6:2}
print("PASS 51 threshold edges, 30 triangles and degrees", degree, "for the trial")
