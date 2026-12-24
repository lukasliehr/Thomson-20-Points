import Mathlib

/-!
# The Thomson problem for 20 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 20`: the minimizer consists of the two poles and of the
corners of six equilateral triangles, two above the equator, two below it and two on it; it is
unique up to orthogonal transformations and relabelling of the points, its symmetry group is the
group `D₃ₕ` of a prism over an equilateral triangle, which has twelve elements, and its convex hull
is a polyhedron with 54 edges and 36 triangular faces.

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase_WithProofs.lean`.
-/

noncomputable section

namespace Thomson20

open Real

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 20 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 190 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 20 → Point) : ℝ :=
  ∑ i : Fin 20, ∑ j : Fin 20 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 20)` is the type of the permutations of the
labels `0, …, 19`. -/
def Congruent (Y Z : Fin 20 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 20)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 20 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## Two poles and six triangles -/

/-- The corner `j` of an equilateral triangle on the sphere: the point at the height `z` with the
longitude `φ + 2πj/3`. The three corners `j = 0, 1, 2` lie on the circle of the radius `√(1 - z²)`
at the height `z`, and `φ` is the longitude of the corner `0`. Here `!₂[x, y, z]` is the Euclidean
vector with coordinates `(x, y, z)`. -/
def corner (z φ : ℝ) (j : ℕ) : Point :=
  !₂[√(1 - z ^ 2) * cos (φ + 2 * π * j / 3), √(1 - z ^ 2) * sin (φ + 2 * π * j / 3), z]

/-- `X(a, b, c)` consists of the north pole, of the south pole, and of the corners of six
equilateral triangles: two at the heights `a` and `-a`, two at the heights `b` and `-b`, which are
turned by `π/3`, that is, by 60 degrees, against the first two, and two on the equator, whose
corners have the longitudes `±arccos c`, `±arccos c + 2π/3` and `±arccos c + 4π/3`. Here
`![x₀, …, x₁₉]` is the family with the entries `x₀, …, x₁₉`. -/
def X (a b c : ℝ) : Fin 20 → Point :=
  ![!₂[0, 0, 1], !₂[0, 0, -1],
    corner a (π / 3) 0, corner a (π / 3) 1, corner a (π / 3) 2,
    corner (-a) (π / 3) 0, corner (-a) (π / 3) 1, corner (-a) (π / 3) 2,
    corner b 0 0, corner b 0 1, corner b 0 2,
    corner (-b) 0 0, corner (-b) 0 1, corner (-b) 0 2,
    corner 0 (arccos c) 0, corner 0 (arccos c) 1, corner 0 (arccos c) 2,
    corner 0 (-arccos c) 0, corner 0 (-arccos c) 1, corner 0 (-arccos c) 2]

/-- `(a, b, c)` is a critical point: it lies in the box `[0.693, 0.694] × [0.542, 0.543] ×
[0.819, 0.820]`, and the three partial derivatives of the energy `E(X(x, y, z))`, as a function of
the three real variables `x, y, z`, vanish at `(a, b, c)`. In Lean `HasFDerivAt f 0 q` says that
the function `f` is differentiable at `q` with the derivative `0`. -/
def IsCriticalPoint (a b c : ℝ) : Prop :=
  0.693 ≤ a ∧ a ≤ 0.694 ∧ 0.542 ≤ b ∧ b ≤ 0.543 ∧ 0.819 ≤ c ∧ c ≤ 0.820 ∧
    HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => E (X (q 0) (q 1) (q 2))) 0 ![a, b, c]

/-! ## The symmetry group -/

/-- The two signs. -/
def signs : Fin 2 → ℝ :=
  ![1, -1]

/-- The twelve symmetries of a prism over an equilateral triangle whose axis is the third
coordinate axis: the map `symmetry k s t` multiplies the second coordinate of a point by `signs s`
and its third coordinate by `signs t`, and then rotates the point by the angle `2πk/3` about this
axis. For `s = 0` and `t = 0` these are the three rotations about the axis, the identity among
them. The maps with `s = 1` and `t = 0` are the reflections in three planes through the axis, the
maps with `s = 1` and `t = 1` are the rotations by `π` about three axes in the plane of the
equator, and the maps with `s = 0` and `t = 1` are the three rotations about the axis, each
composed with the reflection in the plane of the equator. -/
def symmetry (k : Fin 3) (s t : Fin 2) (p : Point) : Point :=
  !₂[cos (2 * π * k / 3) * p 0 - sin (2 * π * k / 3) * (signs s * p 1),
    sin (2 * π * k / 3) * p 0 + cos (2 * π * k / 3) * (signs s * p 1),
    signs t * p 2]

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of
`Z` onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 19}` of the points of `Z`, and
`f '' S` is the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 20 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the group `D₃ₕ` of a prism over an equilateral triangle: the
twelve maps `symmetry k s t` are symmetries of `Z`, and every orthogonal transformation that is a
symmetry of `Z` is one of them. Here `⇑U` is the orthogonal transformation `U` as a map of
`ℝ³`. -/
def HasSymmetryGroupD3h (Z : Fin 20 → Point) : Prop :=
  (∀ k s t, IsSymmetry (symmetry k s t) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ k s t, ⇑U = symmetry k s t

/-! ## The polyhedron -/

/-- The 54 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 20 × Fin 20) :=
  [(0, 2), (0, 3), (0, 4), (0, 8), (0, 9), (0, 10), (1, 5), (1, 6), (1, 7), (1, 11), (1, 12),
   (1, 13), (2, 8), (2, 9), (2, 14), (2, 18), (3, 9), (3, 10), (3, 15), (3, 19), (4, 8), (4, 10),
   (4, 16), (4, 17), (5, 11), (5, 12), (5, 14), (5, 18), (6, 12), (6, 13), (6, 15), (6, 19),
   (7, 11), (7, 13), (7, 16), (7, 17), (8, 11), (8, 14), (8, 17), (9, 12), (9, 15), (9, 18),
   (10, 13), (10, 16), (10, 19), (11, 14), (11, 17), (12, 15), (12, 18), (13, 16), (13, 19),
   (14, 18), (15, 19), (16, 17)]

/-- The 36 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 20 × Fin 20 × Fin 20) :=
  [(0, 2, 8), (0, 2, 9), (0, 3, 9), (0, 3, 10), (0, 4, 8), (0, 4, 10), (1, 5, 11), (1, 5, 12),
   (1, 6, 12), (1, 6, 13), (1, 7, 11), (1, 7, 13), (2, 8, 14), (2, 9, 18), (2, 14, 18),
   (3, 9, 15), (3, 10, 19), (3, 15, 19), (4, 8, 17), (4, 10, 16), (4, 16, 17), (5, 11, 14),
   (5, 12, 18), (5, 14, 18), (6, 12, 15), (6, 13, 19), (6, 15, 19), (7, 11, 17), (7, 13, 16),
   (7, 16, 17), (8, 11, 14), (8, 11, 17), (9, 12, 15), (9, 12, 18), (10, 13, 16), (10, 13, 19)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = c` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ c`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 20 → Point) (S : Set (Fin 20)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 20 vertices `Z 0, …, Z 19`, the 54 edges of the
list `edges` and the 36 triangular faces of the list `triangles`: the faces of `Z` are its single
points, the pairs of `edges` and the triples of `triangles`, and no other sets. -/
def IsPolyhedron (Z : Fin 20 → Point) : Prop :=
  ∀ S : Set (Fin 20), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})

/-! ## The main theorem -/

/-- A decimal number with 100 decimal places, which approximates the height `a` of the theorem. -/
def a₀ : ℝ :=
  0.6934858852542112728359600184935854437202598438121184782234092981714812106280243170553656519499804392

/-- A decimal number with 100 decimal places, which approximates the height `b` of the theorem. -/
def b₀ : ℝ :=
  0.5422222757303874383056787662295076046539586513634672619918073420786647249947383105140215622456633118

/-- A decimal number with 100 decimal places, which approximates the number `c` of the theorem. -/
def c₀ : ℝ :=
  0.8192365638199402164507574641707078911177194693150258290479297889975481116926715685204924069593581838

/-- A decimal number with 100 decimal places, which approximates the minimal energy from below. -/
def E₀ : ℝ :=
  150.8815683337565033884013977201939530942796706073823694265339459040518099651010769682492552224304702352

/-- **The Thomson problem for 20 points.** There are real numbers `a`, `b`, `c` with the following
properties.

* `a`, `b`, `c` agree with the decimal numbers `a₀`, `b₀`, `c₀` up to `10⁻¹⁰⁰`.
* `(a, b, c)` is the only critical point: it is the only point of the box
  `[0.693, 0.694] × [0.542, 0.543] × [0.819, 0.820]` at which the partial derivatives of the energy
  `E(X(x, y, z))` vanish. This determines `a`, `b`, `c`.
* `X(a, b, c)` is a configuration of 20 distinct points on the unit sphere, every such
  configuration `Y` satisfies `E(X(a, b, c)) ≤ E(Y)`, and equality holds exactly when `Y` arises
  from `X(a, b, c)` by an orthogonal transformation and a relabelling of the points.
* The symmetry group of `X(a, b, c)` is the group `D₃ₕ` of a prism over an equilateral triangle: the
  twelve maps `symmetry k s t` map the set of the points of `X(a, b, c)` onto itself, and they are
  the only orthogonal transformations with this property.
* The convex hull of `X(a, b, c)` is a polyhedron with 20 vertices, 54 edges and 36 triangular
  faces: a plane that has all points of `X(a, b, c)` on one side and contains one of them contains
  exactly one of them, or the two points of one of the 54 edges, or the three points of one of the
  36 triangles, and each of these sets occurs.
* The minimal energy `E(X(a, b, c))` lies strictly between `E₀` and `E₀ + 10⁻¹⁰⁰`, so that the
  digits of `E₀` are its first 100 decimal places.

Every minimizer arises from `X(a, b, c)` by an orthogonal transformation and a relabelling of the
points, so that its symmetry group and its convex hull arise from those of `X(a, b, c)` by the
same orthogonal transformation. -/
theorem thomson_20_points :
    ∃ a b c : ℝ,
      |a - a₀| ≤ 1 / 10 ^ 100 ∧ |b - b₀| ≤ 1 / 10 ^ 100 ∧ |c - c₀| ≤ 1 / 10 ^ 100 ∧
      (∀ x y z, IsCriticalPoint x y z ↔ x = a ∧ y = b ∧ z = c) ∧
      IsUniqueMinimizer (X a b c) ∧
      HasSymmetryGroupD3h (X a b c) ∧
      IsPolyhedron (X a b c) ∧
      E₀ < E (X a b c) ∧ E (X a b c) < E₀ + 1 / 10 ^ 100 := by
  sorry

end Thomson20
