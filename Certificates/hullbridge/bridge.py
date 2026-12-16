"""Convert a certified Gram radius into pair bounds after Procrustes alignment."""
from check import *
def covariance():
    # Rational Gram of the three columns of the normalized table.
    rows=[list(map(int,r.split())) for r in (case/'reference.txt').read_text().splitlines()]
    assert len(rows)==20 and all(len(p)==3 and any(p) for p in rows)
    rho=Q(664,100)
    C=[[sum(Q(v[i]*v[j],sum(x*x for x in v)) for v in rows)-rho*(i==j)
         for j in range(3)] for i in range(3)]
    for i in range(3):
        assert C[i][i]>0
        for j in range(i+1,3):
            for k in range(i+1,3):
                C[j][k]-=C[j][i]*C[i][k]/C[i][i]
    return rho

def bridge(radius,halfwidth):
    rho=covariance()
    S=3*radius**2/rho
    for _ in range(5):
        assert rho>S/2
        S=radius**2/(rho-S/2)
    assert halfwidth>Q(1,10**11)
    assert 2*S < (halfwidth-Q(1,10**11))**2
    print("PASS. Procrustes alignment forces product deviations below",float(halfwidth))
