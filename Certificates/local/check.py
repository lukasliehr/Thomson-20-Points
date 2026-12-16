"""Interval certificate of the Thomson-20 solution in a labelled Gram ball."""
from pathlib import Path
from itertools import combinations, product
from flint import arb as A, arb_mat as M, ctx

if not __debug__:
    raise RuntimeError("Run without -O")
ctx.prec = 440
n, m = 20, 60
pairs = list(combinations(range(n), 2))
seed = (
    "0.693485885254211272835960018493585443720259843812118478223409298171481210628024317055365651949980439257244409",
    "0.542222275730387438305678766229507604653958651363467261991807342078664724994738310514021562245663311896665741",
    "0.819236563819940216450757464170707891117719469315025829047929788997548111692671568520492406959358183896587532",
)
energy = "150.8815683337565033884013977201939530942796706073823694265339459040518099651010769682492552224304702352"
rings = ((2, 10, 7), (19, 14, 5), (9, 11, 3), (0, 18, 8), (15, 16, 12), (6, 17, 1))


def eye(size):
    z = M(size, size)
    for i in range(size):
        z[i, i] = 1
    return z


def pd(z):
    """LDL^T for the symmetric matrix enclosed by the lower triangle."""
    size = z.nrows()
    assert z.ncols() == size
    v = z.tolist()
    for i in range(size):
        assert v[i][i] > 0, (i, v[i][i])
        for j in range(i + 1, size):
            c = v[j][i] / v[i][i]
            for k in range(i + 1, j + 1):
                v[j][k] -= c * v[k][i]


def dot(p, q):
    return sum(a * b for a, b in zip(p, q, strict=True))


def geometry(parameters):
    # In each row give the point, parameter index, first and second derivatives.
    rows = [None] * n
    for pole, sign in ((4, 1), (13, -1)):
        rows[pole] = ([A(0), A(0), A(sign)], 0, [A(0)]*3, [A(0)]*3)
    h = A(1) / 2
    t = A(3).sqrt() / 2
    phases = [(1, 0), (h, t), (-h, t), (-1, 0), (-h, -t), (h, -t)]
    for k, labels in enumerate(rings):
        a = k // 2
        e = 1 if k % 2 == 0 else -1
        z = parameters[a]
        r = (1 - z*z).sqrt()
        for j, i in enumerate(labels):
            c, s = phases[2*j + (a == 0)]
            if a < 2:
                p = [r*c, r*s, e*z]
                dp = [-z*c/r, -z*s/r, A(e)]
                ddp = [-c/r**3, -s/r**3, A(0)]
            else:
                p = [z*c - e*r*s, z*s + e*r*c, A(0)]
                dp = [c + e*z*s/r, s - e*z*c/r, A(0)]
                ddp = [e*s/r**3, -e*c/r**3, A(0)]
            rows[i] = p, a, dp, ddp
    return rows


def restricted(parameters):
    rows = geometry(parameters)
    g, H = M(3, 1), M(3, 3)
    for i, j in pairs:
        p, a, dp, ddp = rows[i]
        q, b, dq, ddq = rows[j]
        u2 = 2 - 2*dot(p, q)
        assert u2 > 0
        f = 1/u2.sqrt()
        v = [A(0)]*3
        v[a] += dot(dp, q)
        v[b] += dot(p, dq)
        for k in range(3):
            g[k, 0] += f**3 * v[k]
            for l in range(3):
                H[k, l] += 3 * f**5 * v[k]*v[l]
        H[a, a] += f**3 * dot(ddp, q)
        H[b, b] += f**3 * dot(p, ddq)
        H[a, b] += f**3 * dot(dp, dq)
        H[b, a] += f**3 * dot(dp, dq)
    return g, H


def root():
    mid = [A(t) for t in seed]
    rect = [A(t, "0.00051") for t in (".6935", ".5425", ".8195")]
    for v, lo, ball in zip(mid, (693, 542, 819), rect, strict=True):
        assert ball.contains(A(lo)/1000) and ball.contains(A(lo + 1)/1000)
        assert v - A(".0001") > A(lo)/1000 and v + A(".0001") < A(lo + 1)/1000
    pd(restricted(rect)[1] - eye(3))
    g, _ = restricted(mid)
    assert (g.transpose() * g)[0, 0] < A("1e-208")
    box = [A(t, "1.01e-104") for t in seed]
    for v, ball in zip(mid, box, strict=True):
        assert ball.contains(v - A("1e-104")) and ball.contains(v + A("1e-104"))
    return [p for p, *_ in geometry(box)]


def symmetries():
    # Apply the horizontal mirror, vertical mirror, then a multiple of 120°.
    for h, v, r in product(range(2), range(2), range(3)):
        perm = list(range(n))
        if h:
            perm[4], perm[13] = 13, 4
        for k, labels in enumerate(rings):
            target = k ^ (h if k < 4 else v)
            for j, i in enumerate(labels):
                a = -j - (k < 2) if v else j
                perm[i] = rings[target][(a+r) % 3]
        assert sorted(perm) == list(range(n))
        yield tuple(perm)


def orbits(G, adj):
    group = set(symmetries())
    assert len(group) == 12
    classes = set()
    for i, j in pairs:
        assert all((j in adj[i]) == (g[j] in adj[g[i]]) for g in group)
        classes.add(tuple(sorted({tuple(sorted((g[i], g[j]))) for g in group})))
    assert len(classes) == 26 and sum(map(len, classes)) == len(pairs)
    for a, b in combinations(classes, 2):
        assert abs(G[a[0]]-G[b[0]]) > A("1e-8")


def products(x):
    G = M(x) * M(x).transpose()
    E = sum(1/(2 - 2*G[i, j]).sqrt() for i, j in pairs)
    assert E > A(energy) and E < A(energy) + A("1e-100")
    assert E < A("150.881568334")
    file = Path(__file__).with_name("reference.txt")
    rows = [[A(int(v)) for v in row.split()] for row in file.read_text().splitlines()]
    assert len(rows) == n and all(len(row) == 3 and dot(row, row) > 0 for row in rows)
    P = M(rows) * M(rows).transpose()
    adj = [set() for _ in range(n)]
    extra = set()
    for i, j in pairs:
        t = G[i, j]
        assert abs(t - P[i, j]/(P[i, i]*P[j, j]).sqrt()) < A("1e-101")
        assert t < A(".694")
        if t > A(".5422222755"):
            adj[i].add(j)
            adj[j].add(i)
        elif t > A(".4119900073"):
            assert t < A(".4119900076")
            extra.add((i, j))
        else:
            assert t < A(".3423")
    assert extra == {(0, 9), (3, 8), (11, 18)}
    assert [len(row) for row in adj] == [6 if i in (4, 13) else 5 for i in range(n)]
    assert sum(j in adj[i] and k in adj[i] and k in adj[j]
               for i, j, k in combinations(range(n), 3)) == 30
    eq = set(rings[4]+rings[5])
    top, bot = adj[4], adj[13]
    cycle = (9, 2, 11, 10, 3, 7)
    assert top == set(cycle) and len(top | eq | bot) == 18
    for j, i in enumerate(cycle):
        assert adj[i] & top == {cycle[j-1], cycle[(j+1) % 6]}
        a, b = adj[i] & eq
        assert (b in adj[a]) == (j % 2 == 1)
    assert len({tuple(sorted(adj[i] & top)) for i in eq}) == 6
    assert len({tuple(sorted(adj[i] & eq)) for i in bot}) == 6
    orbits(G, adj)
    print("D3h root and reference verified, E in", energy, "+ (0, 1e-100)", flush=True)
    print("Graph verified, 51 edges, 30 triangles, 12 symmetries, 26 distinct products")


def tensors(x):
    U, W, H = M(n, m), M(3, m), M(m, m)
    C = [M(m, m) for _ in range(m)]
    K = [M(m, m) for _ in range(n)]
    for i, p in enumerate(x):
        for j in range(3):
            U[i, 3*i+j] = p[j]
            W[(j+1) % 3, 3*i+j] = p[(j+2) % 3]
            W[(j+2) % 3, 3*i+j] = -p[(j+1) % 3]
            K[i][3*i+j, 3*i+j] = A("4.525")
    for i, j in pairs:
        s = dot(x[i], x[j])
        u2 = 2-2*s
        assert u2 > A(".61")
        f = 1/u2.sqrt()
        a, b, c = f**3/2, 3*f**5/2, 5*f**7/2
        for t in range(3):
            K[i][3*j+t, 3*j+t] = K[j][3*i+t, 3*i+t] = 9*f**5/8
        I = [3*i+t for t in range(3)] + [3*j+t for t in range(3)]
        L = x[j]+x[i]
        for k, l in enumerate(I):
            H[l, l] -= a*s
            H[l, I[(k+3) % 6]] += a
            for p, q in enumerate(I):
                H[l, q] += b*L[k]*L[p]
                C[l][q, I[(p+3) % 6]] += b*L[k]
                for r, v in enumerate(I):
                    C[l][q, v] += c*L[k]*L[p]*L[r]
    radial = U.transpose()*U
    J = eye(m)-radial
    pd(U*H*U.transpose()+eye(n)/10)
    B = J*H*J+18*radial+10*W.transpose()*W
    pd(B-eye(m)*A(".08"))
    for Ki in K:
        pd(30*B-Ki)
    # The radial cross term is cubic. The last two indices are symmetric.
    cross = U*H*J
    for i in range(m):
        for j in range(m):
            C[i][j, j] -= cross[j//3, i]
    sym = [M(m, m, [(C[i][j, k]+C[j][i, k]+C[k][i, j])/3
                    for j in range(m) for k in range(m)]) for i in range(m)]
    return B, sym


def stack(slices):
    return M(m, m*m, [a for c in slices for a in c.entries()])


def cubic(B, C):
    # Preserve the diagonal cubic, moving weight to the uncontracted slot.
    D = A(".62") * (eye(m)+A("1.6")*B).inv()
    Y = (D*stack(C)).tolist()
    inv = B.inv()
    Z = [inv*(c + 2*M(m, m, row) - D*c - c*D) for c, row in zip(C, Y, strict=True)]
    S = stack(Z)*stack([z.transpose() for z in Z]).transpose()
    pd(A("9.4")**2*eye(m)-S)


def local(x):
    ctx.prec = 200
    rho, tau, r = A("6.64"), A(".211"), A(".082")
    pd(M(x).transpose()*M(x) - rho*eye(3))
    assert A(".21") + A(len(pairs)).sqrt()*A("1e-101") < tau
    assert 3*tau**2 / rho < rho
    assert tau**2 < (rho-r**2/2)*r**2
    assert A(2).sqrt()*r < A(".61")/5
    assert (1-A("9.4")*r-30*r**2)*A(".08") > A(".002")
    cubic(*tensors(x))
    print("Local comparison verified, Gram radius 0.21, displacement growth > 0.002")


if __name__ == "__main__":
    X = root()
    products(X)
    local(X)
