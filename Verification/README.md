# Verification record

Both full replays were run on 16 December 2026 on an AMD EPYC 9355P under little-endian Linux, with the [documented dependencies](../VERIFY.md). The machine was shared. Each invocation finished with exit status zero.

| Transcript | Command | Elapsed | User CPU | System CPU |
|---|---|---:|---:|---:|
| [Stored witnesses](direct.log) | `WORKERS=8 MARK_WORKERS=4 bash check.sh` | 3m20.976s | 18m29.883s | 6.162s |
| [Reconstruction](compact.log) | `WORKERS=12 MARK_WORKERS=4 bash check.sh --compact` | 4m38.661s | 52m32.574s | 7.588s |

Both timings include compilation, census reconstruction, the full hierarchy of comparisons and the auxiliary audit. The compact replay ran in a separate copy without the three stored streams. The discovery of the large three-point factors and the preparation of the manuscript are outside these times.

## Final cases

The [source keys](../Certificates/day/index.tsv) refer to the index preserved in the certificate tree. The energy ceiling for a minimizer is $150.881568334$.

| Source row | Certified conclusion |
|---:|---|
| 34560 | Gram radius below 0.005658, within the local uniqueness radius 0.21 |
| 34744 | After 23 initial and 151 further cuts, energy at least 150.881602558688757091 |
| 47496 | After 10 initial and 79 further cuts, energy at least 150.881675011624216669 |
| 48704 | 896 terminal comparisons, including 68 representative intersections |
| 48705 | 155 terminal comparisons |
| 48736 | Energy at least 150.883431334061779539 |

The energy bounds hold on the corresponding restricted domains. They do not measure an energy gap to nearby perturbations of the minimizer.

## Additional checks

[The coverage audit](audit.py) uses the Python standard library. It reconstructs the census intersections, checks the subdivisions of 387 earlier hulls, computes the automorphisms by induced-subgraph search and pairs the open boxes of 48704 in both orders. It also checks the reference adjacency and all 570 pair intervals of the three direct exclusions. Its interval calculation enumerates subsets of common neighbors and uses a separate rational square-root enclosure.

This audit assumes the strict energy comparisons tested by the main readers. The transcripts document the calculation. The mathematical implications and the acceptance tests are described in [the proof](../AnalyticArguments/PROOF.md).

A [second expansion](expansion.log) of the signed edge and support polynomials returned exactly the same displayed lower bounds for 34744 and 47496 as the main comparison. The implementations share the three-point residual checker.
