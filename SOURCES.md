# Methods and source provenance

The [manuscript](AnalyticArguments/PROOF.md) develops the reductions for twenty points. Paths in the implementation notes below are relative to [Certificates](Certificates/). The three earlier repositories are linked at the revisions used for this work.

## Earlier proofs

* [Thomson 15, graph reduction](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve/PROOF.md), [energy](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve/ENERGY.md), [candidate](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve/TOP.md). The labelled interval method, ordered cuts and the underlying typed three-point comparison originate here.
* [Thomson 16, shorter CAP](https://github.com/lukasliehr/Thomson-16-Points/blob/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller/PROOF.md), [stationarity](https://github.com/lukasliehr/Thomson-16-Points/blob/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller/stationary/README.md), [count bounds](https://github.com/lukasliehr/Thomson-16-Points/blob/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller/bounds/README.md). The stationary comparison, count inequalities, Bernstein checks and harmonic factor methods build on this proof.
* [Thomson 18, manuscript](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/AnalyticArguments/PROOF.md) and [code provenance](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/SOURCES.md). The marked endpoints, mixed crossing analysis, triangulation generator, polynomial comparisons, penalties and alignment estimates are adapted from this work.

## Implementation

The earlier proof programs and the author's preliminary study of the Thomson problem for 17 through 32 points supplied reference labels, initial numerical estimates, the harmonic solvers and parts of the verification code. The reductions in [outer](Certificates/outer/), [gap](Certificates/gap/), [reductions](Certificates/reductions/), [valence](Certificates/valence/) and [stars7](Certificates/stars7/) use variants of these Bernstein and marked-pair routines. The labelled [three-point checker](Certificates/hullbridge/check16.py) carries forward the rational certificate algebra with the support, edge and marked-member contributions used here.

For twenty points, the two distinct graphs, the signed inequalities across incident faces, the degree bound, the backward enumeration on degree counts, the marked comparisons on the reference hull and the sharper two-face inequality determine the reduction. The [coverage audit](Verification/audit.py) provides a second check of the interfaces between calculations.

The initial ordering of graphs came from [plantri](https://users.cecs.anu.edu.au/~bdm/plantri/). The verification uses its own [construction](Certificates/leaner/tri.cpp) and [full adjacency comparison](Certificates/leaner/match.cpp). The candidate agrees numerically with the [Cambridge Cluster Database table](https://www-wales.ch.cam.ac.uk/~wales/CCD/Thomson/table.html). Neither the external graph list nor the table is a premise of the theorem.

The manuscript layout follows the [18-point proof](https://github.com/lukasliehr/Thomson-18-Points/tree/df53ccf91e3eb253ad31dd84a2e85274766072ff/AnalyticArguments). The diagram is generated directly from the three parameters given in Section 2.
