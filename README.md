# The Thomson problem for 20 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=20$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
it consists of the two poles and of the corners of six equilateral triangles, that its symmetry
group is the group $D_{3h}$ with twelve elements, that its convex hull is a polyhedron with 54
edges and 36 triangular faces, and where it lies: the three parameters of the configuration and
the minimal energy are given up to $10^{-100}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group
$D_{3h}$, the group of a prism over an equilateral triangle: the rotations by $2\pi/3$ and $4\pi/3$
about the axis through the poles, the reflection in the plane of the equator, the reflections in
three planes through the axis, and their products. These twelve transformations map the minimizer
onto itself, and no other orthogonal transformation does. The two poles are one orbit of the group,
the six points at the heights $\pm a$ are a second one, the six points at the heights $\pm b$ a
third one, and the six points on the equator a fourth one. The second part is the polyhedron: the
points are the vertices of a convex polyhedron with 54 edges and 36 faces, all of which are
triangles, and the theorem lists the edges and the faces. The poles and the points at the heights
$\pm b$ have six neighbours, and the other twelve points have five.

![The minimizer for 20 points on the unit sphere, rotating about the axis through the two poles.](Visualization/thomson-20-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_1,\ldots,y_{20})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{1\le i\lt j\le 20}\frac{1}{\lVert y_i-y_j\rVert}.
```

For a height $z\in[-1,1]$, a longitude $\varphi$ and $j=0,1,2$ let

```math
\kappa_j(z,\varphi)=\Bigl(\sqrt{1-z^2}\,\cos\bigl(\varphi+\tfrac{2\pi j}{3}\bigr),\ \sqrt{1-z^2}\,\sin\bigl(\varphi+\tfrac{2\pi j}{3}\bigr),\ z\Bigr).
```

These three points are the corners of an equilateral triangle in the plane at the height $z$. For
real numbers $a,b,c$ between $0$ and $1$ let $X(a,b,c)=(x_1,\ldots,x_{20})$ be the following twenty
points, where $j=0,1,2$:

| Points | Position | |
| --- | --- | --- |
| $x_1$, $x_2$ | $(0,0,1)$, $(0,0,-1)$ | the two poles |
| $x_{3+j}$ | $\kappa_j(a,\pi/3)$ | a triangle at the height $a$ |
| $x_{6+j}$ | $\kappa_j(-a,\pi/3)$ | the triangle below it at the height $-a$ |
| $x_{9+j}$ | $\kappa_j(b,0)$ | a triangle at the height $b$, turned by $\pi/3$ |
| $x_{12+j}$ | $\kappa_j(-b,0)$ | the triangle below it at the height $-b$ |
| $x_{15+j}$ | $\kappa_j(0,\arccos c)$ | a triangle on the equator |
| $x_{18+j}$ | $\kappa_j(0,-\arccos c)$ | its mirror image on the equator |

For $k=0,1,2$ and signs $s,t\in\lbrace 1,-1\rbrace$ let

```math
R_{k,s,t}(u,v,w)=\varrho^k(u,\ s\,v,\ t\,w),
```

where $\varrho$ is the rotation by $2\pi/3$ about the axis through the poles. Let

```math
\begin{aligned}
a_0&=0.69348588525421127283596001849358544372025984381211\\
&\qquad 84782234092981714812106280243170553656519499804392,\\
b_0&=0.54222227573038743830567876622950760465395865136346\\
&\qquad 72619918073420786647249947383105140215622456633118,\\
c_0&=0.81923656381994021645075746417070789111771946931502\\
&\qquad 58290479297889975481116926715685204924069593581838,\\
E_0&=150.88156833375650338840139772019395309427967060738236\\
&\qquad 94265339459040518099651010769682492552224304702352.
\end{aligned}
```

The two lines of digits of each number are to be read as one number with 100 decimal places.

## Formalized theorem

**Theorem.** There exist real numbers $a,b,c$ with $|a-a_0|\le10^{-100}$, $|b-b_0|\le10^{-100}$ and
$|c-c_0|\le10^{-100}$ such that the configuration $X=X(a,b,c)$ has the following properties:

1. The point $(a,b,c)$ is the only critical point of the function $(u,v,w)\mapsto E(X(u,v,w))$ in
   the box $[0.693,0.694]\times[0.542,0.543]\times[0.819,0.820]$.
2. $X$ consists of 20 distinct points of $S^2$. Every configuration $Y$ of 20 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.
3. The symmetry group of $X$ is the group $D_{3h}$: the twelve transformations $R_{k,s,t}$ map the
   set $\lbrace x_1,\ldots,x_{20}\rbrace$ onto itself, and they are the only orthogonal
   transformations of $\mathbb{R}^3$ with this property.
4. The convex hull of $X$ is a polyhedron with 20 vertices, 54 edges and 36 triangular faces. Its
   faces are the triangles with the corners $x_i,x_j,x_k$ for the 36 triples $(i,j,k)$ below, and
   its edges are the 54 sides of these triangles. Precisely: if a plane has all points of $X$ on
   one side and contains at least one of them, then the points of $X$ in the plane are a single
   point, or the two end points of an edge, or the three corners of a face; and every point, every
   edge and every face arises from such a plane.
5. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-100}$.

The 36 triples of the faces are

```math
\begin{gathered}
(1,3,9),\ (1,3,10),\ (1,4,10),\ (1,4,11),\ (1,5,9),\ (1,5,11),\\
(2,6,12),\ (2,6,13),\ (2,7,13),\ (2,7,14),\ (2,8,12),\ (2,8,14),\\
(3,9,15),\ (3,10,19),\ (3,15,19),\ (4,10,16),\ (4,11,20),\ (4,16,20),\\
(5,9,18),\ (5,11,17),\ (5,17,18),\ (6,12,15),\ (6,13,19),\ (6,15,19),\\
(7,13,16),\ (7,14,20),\ (7,16,20),\ (8,12,18),\ (8,14,17),\ (8,17,18),\\
(9,12,15),\ (9,12,18),\ (10,13,16),\ (10,13,19),\ (11,14,17),\ (11,14,20).
\end{gathered}
```

By the second property every minimizer arises from $X$ by an orthogonal transformation $U$ and a
relabelling. So its symmetry group consists of the twelve transformations $USU^{-1}$, where $S$
runs through the symmetry group of $X$, and its convex hull is a polyhedron with the same edges
and faces after the relabelling. By the fifth property the digits of $E_0$ are the first 100
decimal places of the minimal energy.

`thomson_20_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib.

```lean
theorem thomson_20_points :
    ∃ a b c : ℝ,
      |a - a₀| ≤ 1 / 10 ^ 100 ∧ |b - b₀| ≤ 1 / 10 ^ 100 ∧ |c - c₀| ≤ 1 / 10 ^ 100 ∧
      (∀ x y z, IsCriticalPoint x y z ↔ x = a ∧ y = b ∧ z = c) ∧
      IsUniqueMinimizer (X a b c) ∧
      HasSymmetryGroupD3h (X a b c) ∧
      IsPolyhedron (X a b c) ∧
      E₀ < E (X a b c) ∧ E (X a b c) < E₀ + 1 / 10 ^ 100
```

The properties are the following definitions of the same file. `IsCriticalPoint x y z` says that
the point lies in the box of the first property and that the three partial derivatives vanish
there. `symmetry k s t` is the map $R_{k,s,t}$, where `s` and `t` are positions in the list `signs`
of the numbers $1$ and $-1$, and `IsSymmetry f Z` says that `f` maps the set of the points of `Z`
onto itself. In the last two definitions `edges` and `triangles` are the lists of the 54 pairs and
of the 36 triples, and `inner ℝ u p` is the inner product. Lean numbers the points from 0 to 19 and
the coordinates from 0 to 2.

```lean
def IsCriticalPoint (a b c : ℝ) : Prop :=
  0.693 ≤ a ∧ a ≤ 0.694 ∧ 0.542 ≤ b ∧ b ≤ 0.543 ∧ 0.819 ≤ c ∧ c ≤ 0.820 ∧
    HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => E (X (q 0) (q 1) (q 2))) 0 ![a, b, c]

def symmetry (k : Fin 3) (s t : Fin 2) (p : Point) : Point :=
  !₂[cos (2 * π * k / 3) * p 0 - sin (2 * π * k / 3) * (signs s * p 1),
    sin (2 * π * k / 3) * p 0 + cos (2 * π * k / 3) * (signs s * p 1),
    signs t * p 2]

def HasSymmetryGroupD3h (Z : Fin 20 → Point) : Prop :=
  (∀ k s t, IsSymmetry (symmetry k s t) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ k s t, ⇑U = symmetry k s t

def IsFace (Z : Fin 20 → Point) (S : Set (Fin 20)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

def IsPolyhedron (Z : Fin 20 → Point) : Prop :=
  ∀ S : Set (Fin 20), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})
```

<table><tr><td>

**Dependencies:** The proof of `thomson_20_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/T20/Complete.lean](LeanCode/T20/Complete.lean): `T20.complete`, the theorem in the form
  of the proof, without the polyhedron.
- [LeanCode/T20/Localization.lean](LeanCode/T20/Localization.lean): the statement
  `T20.GlobalLocalization` that every configuration in equilibrium whose energy is at most that of
  the candidate, up to a small margin, lies near the candidate after a relabelling of its points,
  and the derivation `T20.showcase_of_localization` of the theorem from it.
- [LeanCode/T20/VerifiedCandidate.lean](LeanCode/T20/VerifiedCandidate.lean),
  [LeanCode/T20/LocalRigidity.lean](LeanCode/T20/LocalRigidity.lean) and
  [LeanCode/T20/CandidateSymmetry.lean](LeanCode/T20/CandidateSymmetry.lean): the local analysis.
  `T20.verified_candidate` contains the critical point and the decimal places,
  `T20.Local.local_rigidity` the uniqueness near the candidate, and `T20.candidate_symmetry` the
  symmetry group.
- [LeanCode/T20/Independent12/MinimumCover.lean](LeanCode/T20/Independent12/MinimumCover.lean):
  `T20.GeometricAtlas.minimum_cover` says that the convex hull of every such configuration has,
  with some numbering of the points, one of the 33,493 triangulations of a list.
- [LeanCode/T20/PairExclusion.lean](LeanCode/T20/PairExclusion.lean),
  [LeanCode/T20/FaceArchiveComplete.lean](LeanCode/T20/FaceArchiveComplete.lean) and
  [LeanCode/T20/TerminalComplete.lean](LeanCode/T20/TerminalComplete.lean): the bounds for the
  energy that exclude 24,420 and 9,067 triangulations of the list, and those for the last six,
  one of which is the triangulation of the minimizer.
- [LeanCode/T20/Polyhedron.lean](LeanCode/T20/Polyhedron.lean): the polyhedron.
  `T20.Polyhedron.polyhedron_of_close` proves the statement on the faces for every configuration
  whose coordinates differ from those of a table of decimal numbers by at most $10^{-10}$. It rests
  on facts about the table that the kernel decides in integers, and on no certificate.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [Certificates](Certificates) | The numerical certificates, stored compressed: 51,718 generated Lean modules with exact data, the kernel checks and the statements that follow from them, and 14,204 binary tables that these modules read. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem. |
| [LeanCode](LeanCode) | The Lean code of the verification: checkers, soundness theorems, the geometry of the convex hull, the enumeration of the triangulations, local analysis, symmetry group and polyhedron. |
| [Visualization](Visualization) | The animation above, an SVG file, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the certificates and to compile the library,
the certificates and both showcase files, run in the root of the repository

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` unpacks the
generated modules and the tables of the certificates and compares all modules and tables with the
SHA-256 values of [Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3
only. Lean reads the tables while it compiles the modules, by paths relative to the root of the
repository.

`LEAN_NUM_THREADS` is the number of modules compiled at a time. The memory decides how many these
can be: in a sample with one module of every family of generated modules, most modules needed less
than 10 GB and the largest 23 GB, and the last module, `Showcase_WithProofs`, needs 17 GB. A
complete build compiles 53,222 modules of this repository on top of Mathlib. The modules were
compiled in stages on one server, and one uninterrupted build has not been timed; extrapolated from
the sample, it takes about 400 hours of CPU time. The unpacked files need about 10 GB of disk space,
and the `.lake` directory needs about 75 GB in addition to Mathlib.

## Acknowledgment

This edition develops the proof and the certificates of Lukas Liehr for 20 points,
[Thomson-20-Points](https://github.com/lukasliehr/Thomson-20-Points/tree/2d4c738c7ad1a024a540e1067dd5da743e362950),
revision `2d4c738c7ad1`. Much of the geometric argument is adapted from that manuscript.
