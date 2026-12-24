# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has two parts, which meet in a neighbourhood of one configuration. Both rest on
certificates and on analytic arguments.

* Sections 1 and 2 state the theorem and the two parts: a local comparison, which says that every
  configuration of the neighbourhood has at least the energy of the configuration $X(a,b,c)$ of the
  theorem, with equality only for its images under orthogonal transformations, and a global
  comparison, which says that every configuration in equilibrium whose energy is not larger than
  that of $X(a,b,c)$, up to a small margin, lies in the neighbourhood after a relabelling of its
  points. They derive existence and uniqueness of the minimizer from the two.
* Section 3 proves the local comparison and the statements on $X(a,b,c)$: the critical point with
  the 100 decimal places, the equations of equilibrium, which follow from the symmetries, the
  symmetry group, the alignment of a configuration with $X(a,b,c)$, and the increase of the energy.
  The Lean files are those of [LeanCode/T20](../LeanCode/T20) with names that begin with
  `Candidate`, `Numeric` and `Local`.
* Section 4 contains the inequalities for the energy: the sums that are nonnegative for every
  configuration, the use of the equations of equilibrium in them, the distribution over triples of
  points, and the polynomial inequalities by which the certificates are checked.
* Section 5 derives the first properties of a configuration in equilibrium with small energy: the
  separation of the points, the numbers of near points, the covering of the sphere, the arcs that
  do not cross, and the common neighbours of two points. The Lean files are those with names that
  begin with `Sep` and `Geometry`, and those of [Gap](../LeanCode/T20/Gap).
* Sections 6 and 7 study the convex hull. A triangulation of its boundary has 54 edges and 36
  triangles, every cycle of three edges bounds a triangle, and every vertex has between four and
  seven neighbours. At most five vertices have four or seven neighbours. The sections also contain
  the bounds for the distances of the pairs that are not edges, and three inequalities for the
  triangles. The Lean files are those with names that begin with `Hull`, and those of
  [Five](../LeanCode/T20/Five), [Common](../LeanCode/T20/Common),
  [ShortArc](../LeanCode/T20/ShortArc), [Contact](../LeanCode/T20/Contact) and
  [V16](../LeanCode/T20/V16).
* Section 8 contains the enumeration of the triangulations. Every triangulation of this kind can be
  reduced to the octahedron by the contraction of edges, and the reverse process leads to a list of
  33,493 triangulations. The theorem is `T20.GeometricAtlas.minimum_cover` in
  [Independent12/MinimumCover.lean](../LeanCode/T20/Independent12/MinimumCover.lean).
* Section 9 excludes all triangulations of the list but six by bounds for the energy: 24,420 by a
  bound that uses only pairs of points, and 9,067 by a bound that uses the triangles. The Lean files
  are those with names that begin with `Pair` and `Face`.
* Section 10 excludes five of the remaining six triangulations, and Section 11 shows that a
  configuration with the last one lies in the neighbourhood. The Lean files are those of
  [Chamber](../LeanCode/T20/Chamber), [Rank](../LeanCode/T20/Rank) and
  [RefPrice](../LeanCode/T20/RefPrice), and those with names that begin with `Octa` and
  `Reference`.
* Section 12 proves that the convex hull of the minimizer is a polyhedron with 54 edges and 36
  triangular faces. The statement holds for every configuration within $10^{-10}$ of a table of
  decimal numbers: the signs of finitely many determinants of the table decide which planes
  through three points have all other points on one side. The Lean file is
  [Polyhedron.lean](../LeanCode/T20/Polyhedron.lean).
* Section 13 lists the parts of the proof in Lean.

The note numbers the twenty points as the certificates do. The statement of
[Showcase.lean](../Showcase.lean) lists them in another order, with the two poles first; Table 1 of
the note gives both numbers of every point.
