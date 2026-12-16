"""N20 configuration in survey label order for the N18 symmetric solver."""
from pathlib import Path
import itertools,json,os
from fractions import Fraction as Q
case=Path(__file__).parent
meta=json.loads((case/'graph.json').read_text())
group=meta['automorphisms']
pairs=list(itertools.combinations(range(20),2))
orbits=meta['pair_orbits']
cent={}
for o in orbits:
 for i,j in o['entries']:
  cent[i,j]=Q(round(Q(o['t'])*10**12),10**12)
centers=[cent[e] for e in pairs]
