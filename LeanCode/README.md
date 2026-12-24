# LeanCode

The Lean code of the verification: the checkers with their soundness theorems, the geometry of the
convex hull, the enumeration of the triangulations, and the analytic part of the proof. The folder
is the source directory of three Lake libraries; the module `T20.Complete` is the file
`T20/Complete.lean`.

| Path | Contents |
| --- | --- |
| [T20](T20) | The proof of the theorem for 20 points. The folder holds 1,444 modules with 99,394 lines: definitions, soundness theorems, the analytic arguments, and checks with little data. The 51,718 generated modules of the certificates are modules of the same library. They are stored in [Certificates](../Certificates), and [Certificates/unpack.py](../Certificates/unpack.py) writes them into this folder. |
| [CAP](CAP) | Checkers and soundness theorems that are not specific to 20 points, from the library Lean4CAP: evaluation in the kernel and packed arithmetic (`Core`), finite enumeration (`Enum`), interval arithmetic (`Interval`), the passage from a positive definite matrix to a bound near a critical point (`LocalMin`), positive definite matrices (`PSD`), the three-point bound (`Schema`), the sign of a polynomial on a box by subdivision of Bernstein coefficients (`Subdivision`), a polynomial below the Coulomb potential on an interval (`UniPos`), and weighted sums of squares (`Wsos`). 57 files with 14,286 lines. |
| [CAPNumeral](CAPNumeral) | The notation `hex% "…"` for large natural numbers. It is an elaborator that only produces `Nat` literals, and the kernel checks every statement about them. |

The proof ends in [Showcase_WithProofs.lean](../Showcase_WithProofs.lean), which derives the theorem
`Thomson20.thomson_20_points` from `T20.complete` of [T20/Complete.lean](T20/Complete.lean) and from
`T20.Polyhedron.polyhedron_of_close` of [T20/Polyhedron.lean](T20/Polyhedron.lean).

The three libraries consist of the modules that these two theorems import, directly or through other
modules. Except for `T20/Polyhedron.lean`, which was added for this edition, they are byte for byte
the modules of the verified build.

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean kernel
proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. The elaborator `hex%` only writes number literals, which the kernel checks
like every other term. The library `T20` defines ten further elaborators of this kind, among them
`batchSlice%` ([T20/Rank/BatchInput.lean](T20/Rank/BatchInput.lean)), `censusSlice%`
([T20/CensusSlice.lean](T20/CensusSlice.lean)), `fileSlice%`
([T20/RoutingInput.lean](T20/RoutingInput.lean)) and `gapWord%`
([T20/Gap/Payload.lean](T20/Gap/Payload.lean)). Most of them read a part of a table of the
certificates, and the others compute a number from a definition; all of them return `Nat` or `Int`
literals, and the kernel checks every statement about these. No file uses `native_decide`, `sorry`
or an additional axiom.

## The modules of T20

The names of the modules grew with the proof. The beginning of a name is the name of a family of
modules, or a subfolder of [T20](T20). The table sorts the families by the steps of the proof; the
sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). The third
column gives the number of the modules that are stored in this folder, and the fourth the number of
the generated modules of [Certificates](../Certificates). A family is listed once, although several
steps may use it.

| Families | Section | Modules | Generated | Main theorems |
| --- | ---: | ---: | ---: | --- |
| `Model`, `Minimizer`, `Stationary`, `Physical`, `Localization`, `Assembly`: configurations, energy and congruence; existence of a minimizer; the equations of equilibrium; the derivation of the theorem from the global comparison | 1, 2, 4 | 8 | 0 | `T20.exists_minimizer`, `T20.stationary_weighted`, `T20.showcase_of_localization` |
| `Candidate`, `Numeric`, `Verified`, `Local`, `Action` and others: the critical point with its decimal places, the equilibrium and the symmetry group of $X(a,b,c)$, the alignment, and the increase of the energy | 3 | 44 | 13 | `T20.verified_candidate`, `T20.candidate_symmetry`, `T20.Local.local_rigidity` |
| `Sep`: the separation of the points and the numbers of near points | 5 | 59 | 205 | `T20.Separation.cap0778`, `T20.Separation.common425` |
| `Gap/`, `GapOrdinary/`: common neighbours of two points, by inequalities with a marked pair | 5 | 76 | 387 | `T20.Gap.RangeChecks` |
| `Geometry`, `Strong`, `Spoke`, `SpokeGrid/`: arcs that cross, the covering of the sphere, contacts that are not edges, and the degrees of the vertices | 5 to 7 | 230 | 2,592 | `T20.Crossing.no_meet`, `T20.GeometryStrongCrossing.allBins` |
| `Hull`, `Five/`, `Common/`, `ShortArc/`, `Contact/`: the triangulation of the boundary of the convex hull and the bounds for the pairs that are not edges | 6, 7 | 143 | 8 | `T20.CaseGeometry.Faceted.physical_sphere`, `T20.CaseGeometry.Faceted.upper_degree`, `T20.CaseGeometry.OrientedHull.realizes` |
| `V16/`: at most five vertices have degree four or seven | 7 | 37 | 4 | `T20.CaseGeometry.budget_of_comparison` |
| `Census`, `Independent12/`, `Routing`, `Hist`, `Global`: the enumeration of the triangulations | 8 | 174 | 8,051 | `T20.preferred_census`, `T20.GeometricAtlas.minimum_cover` |
| `Pair`, `Graph`, `Column`, `HarmonicPrice`: the bound that uses only pairs | 9 | 29 | 565 | `T20.Pair.c19_pair_excludes` |
| `Face`, `FaceFast/`, `Quick/`, `Leaf00001`: the bound that uses the triangles | 9 | 224 | 19,042 | `T20.FaceRoute.c18_excludes`, `T20.FaceLeaf0.excluded` |
| `Grid`, `Dihedral`, `Dihedral128/`, `DihedralData/`, `RankGrid/`, `Angle`, `Support` and others: tables of the functions of a triangle, which several bounds share | 9, 10 | 90 | 12,606 | |
| `Octa`: the triangulation $T_5$ | 10 | 47 | 308 | `T20.Octa.energy_lower` |
| `Chamber/`: the triangulations $T_1$ and $T_2$ | 10 | 84 | 1,879 | `T20.Chamber.excluded` |
| `Rank`, `Rank/`, `RankAccess/`: the triangulations $T_3$ and $T_4$ | 10 | 138 | 2,767 | `T20.Rank.both_rows` |
| `Reference`, `RefPrice/`, `Marked`, `Penalty`: the triangulation $T_0$ of the minimizer | 11 | 42 | 3,291 | `T20.ReferenceStage.localizes_reference` |
| `Terminal`, `Reduced`, `Complete` and others: the assembly | 13 | 18 | 0 | `T20.build_atlas`, `T20.terminal_checks`, `T20.conclusion_of`, `T20.complete` |
| `Polyhedron`: the edges and the faces of the convex hull of $X(a,b,c)$ | 12 | 1 | 0 | `T20.Polyhedron.polyhedron_of_close` |

## The labels of the points

The modules of the proof and the certificates number the twenty points from 0 to 19 in an order that
comes from the graph of the edges. The statement of [Showcase.lean](../Showcase.lean) uses another
order, with the two poles first and then the corners of the six triangles. The point $x_{i+1}$ of
the statement, Lean's label $i$, is the point with the following label in the library:

| Statement | 0 | 1 | 2, 3, 4 | 5, 6, 7 | 8, 9, 10 | 11, 12, 13 | 14, 15, 16 | 17, 18, 19 |
| --- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| Points | north pole | south pole | height $a$ | height $-a$ | height $b$ | height $-b$ | equator | equator |
| Library | 4 | 13 | 2, 10, 7 | 19, 14, 5 | 9, 11, 3 | 0, 18, 8 | 15, 16, 12 | 6, 17, 1 |

[Showcase_WithProofs.lean](../Showcase_WithProofs.lean) contains the proof that both orders describe
the same configuration. The module `T20/Polyhedron.lean` uses the labels of the statement.
