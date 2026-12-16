from geometry import *
def orbs(T):
    c.orbits.clear()
    for e in c.pairs:
        s={tuple(sorted(g[r] for r in e)) for g in c.group}
        if e==min(s):c.orbits.append(dict(pair=e,entries=sorted(s),size=len(s)))
