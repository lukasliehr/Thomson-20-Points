# The Thomson problem for 20 points

[Read the proof (PDF)](AnalyticArguments/Thomson20.pdf) · [Mathematical argument](AnalyticArguments/PROOF.md) · [Verification guide](VERIFY.md) · [Certificates](Certificates/README.md)

This repository contains a computer-assisted proof that the Coulomb energy of 20 distinct points on the unit sphere has **a unique global minimizer up to orthogonal transformations and relabelling**. Each unordered pair is counted once.

$$
E(x_1,\ldots,x_{20})=\sum_{1\le i<j\le20}\frac{1}{\lVert x_i-x_j\rVert},\qquad x_i\in S^2.
$$

## The minimizer

Take the north and south poles. Place equilateral triangles at heights $A$ and $-A$ with initial longitude $\pi/3$, and at heights $B$ and $-B$ with initial longitude zero. Place the last six points on the equator at longitudes $2\pi j/3\pm\phi$ for $j=0,1,2$. The full symmetry group is $D_{3h}$ of order 12.

![The 51 contact arcs on the sphere and the corresponding heights and longitudes. Each color identifies one vertex orbit.](AnalyticArguments/configuration.svg)

| Quantity | Decimal prefix |
|:---|---:|
| $A$ | 0.693485885254211272835960018493 |
| $B$ | 0.542222275730387438305678766229 |
| $\cos\phi$ | 0.819236563819940216450757464170 |
| Minimum energy | 150.881568333756503388401397720193 |

Section 2 of the [manuscript](AnalyticArguments/Thomson20.pdf) defines these parameters by a unique critical point in an explicit box. The [local checker](Certificates/local/check.py) encloses the energy in an interval of width $10^{-100}$ and proves a strict comparison against arbitrary nearby configurations.

## Verify the proof

Install the [dependencies](VERIFY.md#environment) and run from the repository root

```bash
bash check.sh
```

All required witnesses are included. The default route checks stored integer factors. To regenerate the three largest streams and verify the resulting factors, run `bash check.sh --compact`. To check just the candidate, symmetry and local uniqueness, run `bash check.sh --local`.

The [recorded full replays](Verification/README.md) took **3 min 21 s** with stored factors and **4 min 39 s** with reconstruction on a shared AMD EPYC 9355P. These times include compilation and the case audit. The numerical search that produced the larger certificates was performed separately.

## How the global argument works

1. **Control the geometry.** Join pairs at inner product at least $17/40$. Distinguish this contact graph from a triangulation of the convex hull. Every missing contact crosses one hull edge, and at most one edge in each triangular face can be weak.
2. **Enumerate the hulls.** The degrees range from four to seven. A signed inequality on adjacent faces gives $n_4+n_7\le5$. Propagating the allowed degree counts backwards through contractions leaves 33,493 triangulations to cover.
3. **Reduce to six cases.** Individual Legendre bounds, joint triangle inequalities and subdivision leave [six full graph records](Certificates/day/index.tsv). Two interval trees and three labelled three-point inequalities rule out the five alternatives. Section 17 proves the sharper quadratic bound used in the last two comparisons.
4. **Prove uniqueness.** On the reference hull the comparison forces Gram distance below $0.005658$ from the normalized reference. The local uniqueness theorem applies throughout a ball of radius $0.21$.

No symmetry or prescribed contact pattern is assumed for a competing configuration.

## Repository guide

| Location | Contents |
|:---|:---|
| [AnalyticArguments](AnalyticArguments/) | Manuscript, editable source, diagram and typesetting tools |
| [Certificates](Certificates/README.md) | Proof programs, graph records, exact comparisons and checksums |
| [Witnesses](Witnesses/README.md) | Additional integer factors for verification without numerical optimization |
| [Verification](Verification/README.md) | Replay transcripts and a separate check of case coverage and pair intervals |
| [SOURCES.md](SOURCES.md) | Methods and code inherited from the earlier Thomson proofs |

The proof and its implementation are available for independent review. There is no claim of external peer review or formal verification.
