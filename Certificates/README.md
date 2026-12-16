# Certificates for twenty points

Run [check.sh](../check.sh) from the repository root. See the [verification guide](../VERIFY.md) for the environment and the [manuscript](../AnalyticArguments/PROOF.md) for the mathematics. Pair products use the unit sphere, and the Coulomb energy counts each unordered pair once. A hypothetical minimizer is stationary and has energy at most $U=150.881568334$.

## Proof order

The [main driver](cap/combined.sh) launches two sets of calculations concurrently. The implications below are used in mathematical order regardless of when a verifier finishes.

| Steps | Files | What they establish |
|---|---|---|
| 1–3 | [local](local/check.py), [candidate](census/candidate.py) | Enclosed stationary point, full symmetry group, strict local comparison and hull labelling |
| 4–6 | [outer](outer/check.sh), [gap](gap/replay.sh) | Separation, contact graph, short-arc drawing and common neighbors |
| 7–9 | [reductions](reductions/replay.sh), [valence](valence/replay.sh) | Covering, facial triangles, a unique crossing for each missing contact and degrees four through seven |
| 10 | [stars7](stars7/count.sh) | The signed face inequality bounds the number of degree-four and degree-seven vertices |
| 11 | [leaner](leaner/census.sh), [partition](cap/split.py) | Regenerate and compare the 33,493 matrices, then assign each to one comparison |
| 12 | [sieve](cap/early.sh) | Prove 13,664 individual bounds and four pilot trees |
| 13 | [polar](polar/replay.sh) | Sharper bounds on hull nonedges |
| 14 | [faces](faces/replay.sh), [slopes](slopes/verify.cpp), [trees](trees/replay.sh) | Reduce the other 19,825 matrices to 6,598, then 393, then six |
| 15 | [rankend](rankend/replay.sh) | Exclude 48704 and 48705, including the intersections under the involution |
| 16–18 | [hullbridge](hullbridge/check16.py), [initial marks](tight/base.sh), [tight](tight/closure.py) | Force row 34560 into the local uniqueness region |
| 19 | [force](force/core.sh) | Stronger support, crossing and distance restrictions |
| 20 | [fan](fan/check.py) and [octa](octa/Ashort.xz) | Exclude 48736 on the whole earlier domain |
| 20 | [initial cuts](edge3/), [further cuts](move/replay.sh), [chamber](chamber/checked.py) | Exclude 34744 and 47496 with stronger signed edge terms |

## Graph identities

The binary [census input](leaner/accepted.bin.xz) contains twenty little-endian 32-bit adjacency masks per graph. It fixes a labelling order for the comparisons. The [generator](leaner/tri.cpp) starts from the octahedron. The [matching program](leaner/match.cpp) compares full permuted adjacency matrices.

Row IDs refer to [remaining.g6](sieve/remaining.g6), a stable index from the earlier sieve. Each graph6 record has 33 characters plus a newline. After the order character, the bits enumerate pairs by increasing second endpoint. Arrays of pair products use lexicographic order on the two endpoints. The [case ledger](trees/ledger.py) checks full keys and the [last five checks](cap/keys.py) match the keys of the individual exclusions. The proof does not assume completeness of the indexing file.

The [six surviving records](day/index.tsv) include the reference row 34560. The [five other keys](day/open.g6) are the input to the final exclusions. Their presence in this file describes the interface between stages.

## Arithmetic and witnesses

The initial comparisons use the [integer bound](sieve/legendre.cpp) on exact chord intervals. The [face reader](faces/reader.cpp) is compiled separately from the coefficient search. Both readers accept the same record formats in the two [replay routes](../Witnesses/README.md). Success requires the full sets of graph keys to agree.

The three-point certificates store rational Gram factors and polynomial data. [Expansion](hullbridge/compact.py) reconstructs all labelled pairs and triples. [The rational checker](hullbridge/check16.py) accounts for the complete residual and the directed loss. The [additional expansion](chamber/direct.py) gives a second calculation of the stronger support and shared edge terms. All compressed three-point certificates and subdivision trees needed by the two routes are in this directory.

[SHA256SUMS](SHA256SUMS) covers the verification code, data and [auxiliary audit](../Verification/audit.py). Its paths are relative to the repository root. The [stored-stream manifest](../Witnesses/SHA256SUMS) is required only by the direct route.
