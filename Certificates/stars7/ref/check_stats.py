"""N16 angular kernel on two radial intervals."""

from pathlib import Path
import json
import sys

from check import X, Y, Z, one, Q, leg, cheb, gram, test_box


class Counts:
    def __init__(self, path):
        data = json.loads(Path(path).read_text())
        d = 2 ** data["scale"]
        self.F = [gram(R, len(R), d) for R in data["roots"]]
        self.neg = data["noncontact"]
        assert len(self.neg) == len(self.F)
        for k, (A, n) in enumerate(zip(self.F, self.neg)):
            assert 0 < n < len(A) and k + max(n, len(A) - n) - 1 <= 16
        self.Z = [Q(z * z, d * d) for z in data["zonal"]]
        self.c = Q(data["constant"], d)
        self.linear = [Q(z, d) for z in data["linear"]]
        assert len(self.linear) == 4 and len(self.Z) <= 24

    def kernel(self, u, v, w):
        t, a, H = u
        s, b, K = v
        A = w - t * s
        B = (1 - t * t) * (1 - s * s)
        R = [one, A]
        val = 0
        for k, F in enumerate(self.F):
            if k >= 2:
                R.append(2 * A * R[-1] - B * R[-2])
            p = self.neg[k]
            U = range(p, len(F)) if a else range(p)
            V = range(p, len(F)) if b else range(p)
            val += R[k] * sum(
                H[i] * sum(F[r][q] * K[j] for j, q in enumerate(V))
                for i, r in enumerate(U)
            )
        return val
