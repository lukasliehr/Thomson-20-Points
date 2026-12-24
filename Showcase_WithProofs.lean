import Mathlib
import T20.Complete
import T20.Polyhedron

/-!
# The Thomson problem for 20 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 20`: the minimizer consists of the two poles and of the
corners of six equilateral triangles, two above the equator, two below it and two on it; it is
unique up to orthogonal transformations and relabelling of the points, its symmetry group is the
group `D₃ₕ` of a prism over an equilateral triangle, which has twelve elements, and its convex hull
is a polyhedron with 54 edges and 36 triangular faces.

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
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

/-! ## The proof

The library `T20` proves the theorem for the configuration `T20.conf`, with the energy
`T20.energy` and the symmetries `T20.symMap`; `T20.complete` is its main theorem. The lemmas below
translate these into the definitions of this file. The library numbers the points in another order:
the point `i` of `X a b c` is the point `order i` of `T20.conf ![a, b, c]`. -/

/-! ### The configuration -/

theorem cos_third (j : Fin 3) :
    cos (2 * π * ((j : ℕ) : ℝ) / 3) = if j = 0 then 1 else -1 / 2 := by
  have h₁ : cos (2 * π * ((1 : ℕ) : ℝ) / 3) = -1 / 2 := by
    rw [show 2 * π * ((1 : ℕ) : ℝ) / 3 = π - π / 3 by push_cast; ring, cos_pi_sub,
      cos_pi_div_three]
    norm_num
  have h₂ : cos (2 * π * ((2 : ℕ) : ℝ) / 3) = -1 / 2 := by
    rw [show 2 * π * ((2 : ℕ) : ℝ) / 3 = π / 3 + π by push_cast; ring, cos_add_pi,
      cos_pi_div_three]
    norm_num
  fin_cases j
  · simp
  · simpa using h₁
  · simpa using h₂

theorem sin_third (j : Fin 3) :
    sin (2 * π * ((j : ℕ) : ℝ) / 3) = if j = 0 then 0 else if j = 1 then √3 / 2 else -√3 / 2 := by
  have h₁ : sin (2 * π * ((1 : ℕ) : ℝ) / 3) = √3 / 2 := by
    rw [show 2 * π * ((1 : ℕ) : ℝ) / 3 = π - π / 3 by push_cast; ring, sin_pi_sub,
      sin_pi_div_three]
  have h₂ : sin (2 * π * ((2 : ℕ) : ℝ) / 3) = -√3 / 2 := by
    rw [show 2 * π * ((2 : ℕ) : ℝ) / 3 = π / 3 + π by push_cast; ring, sin_add_pi,
      sin_pi_div_three]
    ring
  fin_cases j
  · simp
  · simpa using h₁
  · simpa using h₂

/-- The rotation `T20.turn j` of the library, written with the cosine and the sine. -/
theorem turn_eq (j : Fin 3) (x y z : ℝ) :
    T20.turn j x y z = !₂[cos (2 * π * ((j : ℕ) : ℝ) / 3) * x - sin (2 * π * ((j : ℕ) : ℝ) / 3) * y,
      sin (2 * π * ((j : ℕ) : ℝ) / 3) * x + cos (2 * π * ((j : ℕ) : ℝ) / 3) * y, z] := by
  rw [cos_third, sin_third]
  rfl

/-- The corners of a triangle arise from its first corner by the rotations of the library. -/
theorem corner_eq (z φ : ℝ) (j : Fin 3) :
    corner z φ (j : ℕ) = T20.turn j (√(1 - z ^ 2) * cos φ) (√(1 - z ^ 2) * sin φ) z := by
  rw [turn_eq, corner, cos_add, sin_add]
  refine PiLp.ext fun k => ?_
  fin_cases k
  · change √(1 - z ^ 2) * (_ - _) = _ * (√(1 - z ^ 2) * cos φ) - _ * (√(1 - z ^ 2) * sin φ)
    ring
  · change √(1 - z ^ 2) * (_ + _) = _ * (√(1 - z ^ 2) * cos φ) + _ * (√(1 - z ^ 2) * sin φ)
    ring
  · rfl

/-- The label in the library of the point `i` of this file. -/
def label : Fin 20 → Fin 20 :=
  ![4, 13, 2, 10, 7, 19, 14, 5, 9, 11, 3, 0, 18, 8, 15, 16, 12, 6, 17, 1]

/-- The relabelling as a permutation. -/
def order : Equiv.Perm (Fin 20) :=
  Equiv.ofBijective label (by decide +kernel)

/-- The points of the two upper orbits. -/
theorem corner_upper (z : ℝ) (j : Fin 3) : corner z (π / 3) (j : ℕ) =
    T20.turn j (√(1 - z ^ 2) / 2) (√3 * √(1 - z ^ 2) / 2) z := by
  rw [corner_eq, cos_pi_div_three, sin_pi_div_three]
  congr 1 <;> ring

/-- The points of the two lower orbits. -/
theorem corner_lower (z : ℝ) (j : Fin 3) :
    corner z 0 (j : ℕ) = T20.turn j (√(1 - z ^ 2)) 0 z := by
  rw [corner_eq, cos_zero, sin_zero, mul_one, mul_zero]

/-- The points of the equator. -/
theorem corner_equator {c : ℝ} (hc : -1 ≤ c ∧ c ≤ 1) (j : Fin 3) :
    corner 0 (arccos c) (j : ℕ) = T20.turn j c (1 * √(1 - c ^ 2)) 0 := by
  have one : √(1 - (0 : ℝ) ^ 2) = 1 := by norm_num
  rw [corner_eq, cos_arccos hc.1 hc.2, sin_arccos, one, one_mul]

theorem corner_equator_neg {c : ℝ} (hc : -1 ≤ c ∧ c ≤ 1) (j : Fin 3) :
    corner 0 (-arccos c) (j : ℕ) = T20.turn j c (-1 * √(1 - c ^ 2)) 0 := by
  have one : √(1 - (0 : ℝ) ^ 2) = 1 := by norm_num
  rw [corner_eq, cos_neg, sin_neg, cos_arccos hc.1 hc.2, sin_arccos, one, one_mul, one_mul,
    neg_one_mul]

/-- `X a b c` is the configuration `T20.conf ![a, b, c]` of the library with other labels. -/
theorem X_eq {a b c : ℝ} (hc : -1 ≤ c ∧ c ≤ 1) : X a b c = T20.conf ![a, b, c] ∘ order := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact corner_upper a 0
  · exact corner_upper a 1
  · exact corner_upper a 2
  · exact corner_upper (-a) 0
  · exact corner_upper (-a) 1
  · exact corner_upper (-a) 2
  · exact corner_lower b 0
  · exact corner_lower b 1
  · exact corner_lower b 2
  · exact corner_lower (-b) 0
  · exact corner_lower (-b) 1
  · exact corner_lower (-b) 2
  · exact corner_equator hc 0
  · exact corner_equator hc 1
  · exact corner_equator hc 2
  · exact corner_equator_neg hc 0
  · exact corner_equator_neg hc 1
  · exact corner_equator_neg hc 2

/-! ### The energy and the critical point -/

/-- The energy is the energy of the library. -/
theorem E_eq (Y : Fin 20 → Point) : E Y = T20.energy Y := by
  simp only [E, T20.energy, Finset.sum_filter, one_div]

/-- The energy does not depend on the labels. -/
theorem E_order (Y : Fin 20 → Point) : E (Y ∘ order) = T20.energy Y := by
  rw [E_eq]
  exact T20.energy_congruent ⟨LinearIsometryEquiv.refl ℝ Point, order, fun _ => rfl⟩

theorem vec_eta (p : Fin 3 → ℝ) : ![p 0, p 1, p 2] = p := by
  funext i
  fin_cases i <;> rfl

/-- The critical points are the critical points of the library. -/
theorem isCriticalPoint_iff (a b c : ℝ) : IsCriticalPoint a b c ↔ T20.critical ![a, b, c] := by
  have h₁ : (0.693 : ℝ) = 693 / 1000 := by norm_num
  have h₂ : (0.694 : ℝ) = 694 / 1000 := by norm_num
  have h₃ : (0.542 : ℝ) = 542 / 1000 := by norm_num
  have h₄ : (0.543 : ℝ) = 543 / 1000 := by norm_num
  have h₅ : (0.819 : ℝ) = 819 / 1000 := by norm_num
  have h₆ : (0.820 : ℝ) = 820 / 1000 := by norm_num
  have near (h : (819 : ℝ) / 1000 ≤ c ∧ c ≤ 820 / 1000) :
      (fun q : Fin 3 → ℝ => E (X (q 0) (q 1) (q 2))) =ᶠ[nhds ![a, b, c]]
        fun q => T20.energy (T20.conf q) := by
    have cont : Continuous fun q : Fin 3 → ℝ => q 2 := continuous_apply 2
    have mem : Set.Ioo (-1 : ℝ) 1 ∈ nhds ((![a, b, c] : Fin 3 → ℝ) 2) := by
      refine Ioo_mem_nhds ?_ ?_
      · change (-1 : ℝ) < c
        linarith [h.1]
      · change c < 1
        linarith [h.2]
    filter_upwards [cont.continuousAt.preimage_mem_nhds mem] with q hq
    rw [X_eq ⟨hq.1.le, hq.2.le⟩, vec_eta, E_order]
  unfold IsCriticalPoint T20.critical
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  constructor
  · rintro ⟨a₁, a₂, b₁, b₂, c₁, c₂, h⟩
    exact ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, h.congr_of_eventuallyEq (near ⟨c₁, c₂⟩).symm⟩
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, h⟩
    exact ⟨a₁, a₂, b₁, b₂, c₁, c₂, h.congr_of_eventuallyEq (near ⟨c₁, c₂⟩)⟩

/-! ### The symmetry group -/

theorem range_order (Y : Fin 20 → Point) : Set.range (Y ∘ order) = Set.range Y :=
  order.surjective.range_comp Y

/-- The twelve transformations `T20.symMap` of the library are the maps `symmetry k s t`. -/
theorem symMap_eq (k : T20.SymKey) :
    ∃ s t, ⇑(T20.symMap k) = symmetry k.1 s t := by
  obtain ⟨j, u, v⟩ := k
  refine ⟨if T20.symSign u = 1 then 0 else 1, if T20.symSign v = 1 then 0 else 1, funext fun p => ?_⟩
  rw [T20.symMap_apply, turn_eq]
  cases u <;> cases v <;> norm_num [T20.symSign, symmetry, signs]

theorem exists_symMap (k : Fin 3) (s t : Fin 2) :
    ∃ m : T20.SymKey, ⇑(T20.symMap m) = symmetry k s t := by
  have sg (s : Fin 2) : ∃ u : Bool, T20.symSign u = signs s := by
    fin_cases s
    · exact ⟨false, by simp [T20.symSign, signs]⟩
    · exact ⟨true, by simp [T20.symSign, signs]⟩
  obtain ⟨u, hu⟩ := sg s
  obtain ⟨v, hv⟩ := sg t
  refine ⟨(k, u, v), funext fun p => ?_⟩
  rw [T20.symMap_apply, turn_eq, hu, hv]
  rfl

/-- The symmetry group, from `T20.Action.preserve` and `T20.sym_classified`. -/
theorem hasSymmetryGroupD3h {p : Fin 3 → ℝ} (hb : T20.CandidateBox p)
    (hp : ∀ i, |p i - T20.Numeric.seed i| ≤ 1 / (10 : ℝ) ^ 104) :
    HasSymmetryGroupD3h (T20.conf p ∘ order) := by
  refine ⟨fun k s t => ?_, fun U hU => ?_⟩
  · obtain ⟨m, hm⟩ := exists_symMap k s t
    rw [← hm, IsSymmetry, range_order, ← Set.range_comp]
    exact T20.Action.preserve p m
  · rw [IsSymmetry, range_order, ← Set.range_comp] at hU
    obtain ⟨m, rfl⟩ := T20.sym_classified p hb hp U hU
    obtain ⟨s, t, h⟩ := symMap_eq m
    exact ⟨m.1, s, t, h⟩

/-! ### The polyhedron -/

/-- A square root is close to `y` if the argument lies between the squares of `y - δ` and `y + δ`. -/
theorem sqrt_near {x y δ : ℝ} (hy : 0 ≤ y - δ) (hδ : 0 ≤ δ) (h₁ : (y - δ) ^ 2 ≤ x)
    (h₂ : x ≤ (y + δ) ^ 2) : |√x - y| ≤ δ := by
  have l := Real.le_sqrt_of_sq_le h₁
  have u := Real.sqrt_le_iff.mpr ⟨by linarith, h₂⟩
  rw [abs_le]
  constructor <;> linarith

/-- The product of two numbers that are close to `u` and `v`. -/
theorem mul_near {x y u v δ : ℝ} (hx : |x - u| ≤ δ) (hy : |y - v| ≤ δ) (hu : |u| ≤ 2)
    (hv : |v| ≤ 1) (hδ : δ ≤ 1) : |x * y - u * v| ≤ 4 * δ := by
  have e : x * y - u * v = (x - u) * (y - v) + (x - u) * v + u * (y - v) := by ring
  have h0 : 0 ≤ δ := le_trans (abs_nonneg _) hx
  have p₁ : |(x - u) * (y - v)| ≤ 1 * δ := by
    rw [abs_mul]
    exact mul_le_mul (hx.trans hδ) hy (abs_nonneg _) zero_le_one
  have p₂ : |(x - u) * v| ≤ δ * 1 := by
    rw [abs_mul]
    exact mul_le_mul hx hv (abs_nonneg _) h0
  have p₃ : |u * (y - v)| ≤ 2 * δ := by
    rw [abs_mul]
    exact mul_le_mul hu hy (abs_nonneg _) zero_le_two
  rw [e]
  calc _ ≤ |(x - u) * (y - v) + (x - u) * v| + |u * (y - v)| := abs_add_le _ _
    _ ≤ |(x - u) * (y - v)| + |(x - u) * v| + |u * (y - v)| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ 4 * δ := by linarith

/-- The rotations of the library in coordinates, compared with a row `d` of a table. -/
theorem near_turn_zero {x y z ε : ℝ} {d : Fin 3 → ℝ} (h₀ : |x - d 0| ≤ ε) (h₁ : |y - d 1| ≤ ε)
    (h₂ : |z - d 2| ≤ ε) (k : Fin 3) : |T20.turn 0 x y z k - d k| ≤ ε := by
  have e : T20.turn 0 x y z = !₂[1 * x - 0 * y, 0 * x + 1 * y, z] := rfl
  rw [e, one_mul, zero_mul, sub_zero, zero_mul, one_mul, zero_add]
  fin_cases k
  exacts [h₀, h₁, h₂]

theorem near_turn_one {x y z ε : ℝ} {d : Fin 3 → ℝ} (h₀ : |-x / 2 - √3 * y / 2 - d 0| ≤ ε)
    (h₁ : |√3 * x / 2 - y / 2 - d 1| ≤ ε) (h₂ : |z - d 2| ≤ ε) (k : Fin 3) :
    |T20.turn 1 x y z k - d k| ≤ ε := by
  have e : T20.turn 1 x y z = !₂[-1 / 2 * x - √3 / 2 * y, √3 / 2 * x + -1 / 2 * y, z] := rfl
  rw [e, show -1 / 2 * x - √3 / 2 * y = -x / 2 - √3 * y / 2 by ring,
    show √3 / 2 * x + -1 / 2 * y = √3 * x / 2 - y / 2 by ring]
  fin_cases k
  exacts [h₀, h₁, h₂]

theorem near_turn_two {x y z ε : ℝ} {d : Fin 3 → ℝ} (h₀ : |-x / 2 + √3 * y / 2 - d 0| ≤ ε)
    (h₁ : |-(√3 * x / 2) - y / 2 - d 1| ≤ ε) (h₂ : |z - d 2| ≤ ε) (k : Fin 3) :
    |T20.turn 2 x y z k - d k| ≤ ε := by
  have e : T20.turn 2 x y z = !₂[-1 / 2 * x - -√3 / 2 * y, -√3 / 2 * x + -1 / 2 * y, z] := rfl
  rw [e, show -1 / 2 * x - -√3 / 2 * y = -x / 2 + √3 * y / 2 by ring,
    show -√3 / 2 * x + -1 / 2 * y = -(√3 * x / 2) - y / 2 by ring]
  fin_cases k
  exacts [h₀, h₁, h₂]

/-- Closes a goal `|expression - table entry| ≤ 1 / 10 ^ 10` from the bounds in the context. -/
local macro "table_entry" : tactic => `(tactic|
  (rw [abs_le]
   simp only [T20.Polyhedron.Xdec, T20.Polyhedron.XdecZ, Matrix.cons_val]
   constructor <;> norm_num <;> linarith))

set_option maxHeartbeats 1600000 in
-- Sixty coordinates are compared with the table, one after the other.
/-- The coordinates of the minimizer agree with the table of the library up to `10⁻¹⁰`. -/
theorem coordinates_close {a b c : ℝ} (ha : |a - a₀| ≤ 1 / 10 ^ 100) (hb : |b - b₀| ≤ 1 / 10 ^ 100)
    (hc : |c - c₀| ≤ 1 / 10 ^ 100) (i : Fin 20) (k : Fin 3) :
    |X a b c i k - T20.Polyhedron.Xdec i k| ≤ 1 / 10 ^ 10 := by
  have short {x y d : ℝ} (h : |x - y| ≤ 1 / 10 ^ 100) (hd : |y - d| ≤ 1 / 10 ^ 15) :
      |x - d| ≤ 1 / 10 ^ 14 :=
    calc |x - d| ≤ |x - y| + |y - d| := abs_sub_le _ _ _
      _ ≤ 1 / 10 ^ 100 + 1 / 10 ^ 15 := add_le_add h hd
      _ ≤ 1 / 10 ^ 14 := by norm_num
  have a₁ : |a - 0.693485885254211| ≤ 1 / 10 ^ 14 := short ha (by norm_num [a₀, abs_le])
  have b₁ : |b - 0.542222275730387| ≤ 1 / 10 ^ 14 := short hb (by norm_num [b₀, abs_le])
  have c₁ : |c - 0.819236563819940| ≤ 1 / 10 ^ 14 := short hc (by norm_num [c₀, abs_le])
  clear ha hb hc short
  obtain ⟨a₂, a₃⟩ := abs_le.mp a₁
  obtain ⟨b₂, b₃⟩ := abs_le.mp b₁
  obtain ⟨c₂, c₃⟩ := abs_le.mp c₁
  -- the square root of 3 and the radii of the circles
  have w : |√3 - 1.732050807568877| ≤ 1 / 10 ^ 12 :=
    sqrt_near (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r : |√(1 - a ^ 2) - 0.720470212398252| ≤ 1 / 10 ^ 12 :=
    sqrt_near (by norm_num) (by norm_num) (by nlinarith) (by nlinarith)
  have s : |√(1 - b ^ 2) - 0.840235088354301| ≤ 1 / 10 ^ 12 :=
    sqrt_near (by norm_num) (by norm_num) (by nlinarith) (by nlinarith)
  have t : |√(1 - c ^ 2) - 0.573455711019166| ≤ 1 / 10 ^ 12 :=
    sqrt_near (by norm_num) (by norm_num) (by nlinarith) (by nlinarith)
  -- their products with the square root of 3
  have wr := abs_le.mp (mul_near w r (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num))
  have ws := abs_le.mp (mul_near w s (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num))
  have wt := abs_le.mp (mul_near w t (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num))
  have wc := abs_le.mp (mul_near w (c₁.trans (by norm_num)) (by norm_num [abs_le])
    (by norm_num [abs_le]) (by norm_num))
  have wwr : √3 * (√3 * √(1 - a ^ 2)) = 3 * √(1 - a ^ 2) := by
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  obtain ⟨r₁, r₂⟩ := abs_le.mp r
  obtain ⟨s₁, s₂⟩ := abs_le.mp s
  obtain ⟨t₁, t₂⟩ := abs_le.mp t
  obtain ⟨wr₁, wr₂⟩ := wr
  obtain ⟨ws₁, ws₂⟩ := ws
  obtain ⟨wt₁, wt₂⟩ := wt
  obtain ⟨wc₁, wc₂⟩ := wc
  have hc : -1 ≤ c ∧ c ≤ 1 := by constructor <;> linarith
  have na : √(1 - (-a) ^ 2) = √(1 - a ^ 2) := by rw [neg_sq]
  have nb : √(1 - (-b) ^ 2) = √(1 - b ^ 2) := by rw [neg_sq]
  clear a₁ b₁ c₁ w r s t
  fin_cases i
  · fin_cases k <;> norm_num [X, T20.Polyhedron.Xdec, T20.Polyhedron.XdecZ]
  · fin_cases k <;> norm_num [X, T20.Polyhedron.Xdec, T20.Polyhedron.XdecZ]
  · change |corner a (π / 3) ((0 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 2 k| ≤ _
    rw [corner_upper a 0]
    exact near_turn_zero (d := T20.Polyhedron.Xdec 2) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner a (π / 3) ((1 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 3 k| ≤ _
    rw [corner_upper a 1]
    exact near_turn_one (d := T20.Polyhedron.Xdec 3) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner a (π / 3) ((2 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 4 k| ≤ _
    rw [corner_upper a 2]
    exact near_turn_two (d := T20.Polyhedron.Xdec 4) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner (-a) (π / 3) ((0 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 5 k| ≤ _
    rw [corner_upper (-a) 0, na]
    exact near_turn_zero (d := T20.Polyhedron.Xdec 5) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner (-a) (π / 3) ((1 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 6 k| ≤ _
    rw [corner_upper (-a) 1, na]
    exact near_turn_one (d := T20.Polyhedron.Xdec 6) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner (-a) (π / 3) ((2 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 7 k| ≤ _
    rw [corner_upper (-a) 2, na]
    exact near_turn_two (d := T20.Polyhedron.Xdec 7) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner b 0 ((0 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 8 k| ≤ _
    rw [corner_lower b 0]
    exact near_turn_zero (d := T20.Polyhedron.Xdec 8) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner b 0 ((1 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 9 k| ≤ _
    rw [corner_lower b 1]
    exact near_turn_one (d := T20.Polyhedron.Xdec 9) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner b 0 ((2 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 10 k| ≤ _
    rw [corner_lower b 2]
    exact near_turn_two (d := T20.Polyhedron.Xdec 10) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner (-b) 0 ((0 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 11 k| ≤ _
    rw [corner_lower (-b) 0, nb]
    exact near_turn_zero (d := T20.Polyhedron.Xdec 11) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner (-b) 0 ((1 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 12 k| ≤ _
    rw [corner_lower (-b) 1, nb]
    exact near_turn_one (d := T20.Polyhedron.Xdec 12) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner (-b) 0 ((2 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 13 k| ≤ _
    rw [corner_lower (-b) 2, nb]
    exact near_turn_two (d := T20.Polyhedron.Xdec 13) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner 0 (arccos c) ((0 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 14 k| ≤ _
    rw [corner_equator hc 0]
    exact near_turn_zero (d := T20.Polyhedron.Xdec 14) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner 0 (arccos c) ((1 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 15 k| ≤ _
    rw [corner_equator hc 1]
    exact near_turn_one (d := T20.Polyhedron.Xdec 15) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner 0 (arccos c) ((2 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 16 k| ≤ _
    rw [corner_equator hc 2]
    exact near_turn_two (d := T20.Polyhedron.Xdec 16) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner 0 (-arccos c) ((0 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 17 k| ≤ _
    rw [corner_equator_neg hc 0]
    exact near_turn_zero (d := T20.Polyhedron.Xdec 17) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner 0 (-arccos c) ((1 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 18 k| ≤ _
    rw [corner_equator_neg hc 1]
    exact near_turn_one (d := T20.Polyhedron.Xdec 18) (by table_entry) (by table_entry)
      (by table_entry) k
  · change |corner 0 (-arccos c) ((2 : Fin 3) : ℕ) k - T20.Polyhedron.Xdec 19 k| ≤ _
    rw [corner_equator_neg hc 2]
    exact near_turn_two (d := T20.Polyhedron.Xdec 19) (by table_entry) (by table_entry)
      (by table_entry) k

/-- The polyhedron, from `T20.Polyhedron.polyhedron_of_close`. -/
theorem isPolyhedron {Z : Fin 20 → Point}
    (hZ : ∀ i k, |Z i k - T20.Polyhedron.Xdec i k| ≤ 1 / 10 ^ 10) : IsPolyhedron Z := by
  have inner_eq (u p : Point) : inner ℝ u p = ∑ k, u k * p k := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  have face (S : Set (Fin 20)) :
      IsFace Z S ↔ T20.Polyhedron.IsFace (fun i k => Z i k) S := by
    constructor
    · rintro ⟨h, u, c, hu, hall⟩
      refine ⟨h, fun k => u k, c, fun h0 => hu (PiLp.ext fun k => congrFun h0 k), fun i => ?_⟩
      have := hall i
      rwa [inner_eq] at this
    · rintro ⟨h, u, c, hu, hall⟩
      refine ⟨h, WithLp.toLp 2 u, c, fun h0 => hu (funext fun k => ?_), fun i => ?_⟩
      · exact congrArg (fun v : Point => v k) h0
      · rw [inner_eq]
        exact hall i
  have e₁ : edges = T20.Polyhedron.polyEdges := by decide +kernel
  have e₂ : triangles = T20.Polyhedron.polyTriangles := by decide +kernel
  intro S
  rw [face, e₁, e₂]
  exact T20.Polyhedron.polyhedron_of_close hZ S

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
  obtain ⟨p, hcrit, huniq, hconf, hE₁, hE₂, hmin, -, -⟩ := T20.complete
  obtain ⟨p', hcrit', -, hnear⟩ := T20.Numeric.verified_critical_root
  obtain rfl : p' = p := huniq p' hcrit'
  have hb : T20.CandidateBox p' := ⟨hcrit.1, hcrit.2.1, hcrit.2.2.1⟩
  have hc : -1 ≤ p' 2 ∧ p' 2 ≤ 1 := by
    have h := hb.2.2
    constructor <;> linarith [h.1, h.2]
  have hX : X (p' 0) (p' 1) (p' 2) = T20.conf p' ∘ order := by rw [X_eq hc, vec_eta]
  have digits (i : Fin 3) (d : ℝ) (hd : |T20.Numeric.seed i - d| ≤ 9999 / 10 ^ 104) :
      |p' i - d| ≤ 1 / 10 ^ 100 := by
    calc |p' i - d| ≤ |p' i - T20.Numeric.seed i| + |T20.Numeric.seed i - d| := abs_sub_le _ _ _
      _ ≤ 1 / 10 ^ 104 + 9999 / 10 ^ 104 := add_le_add (hnear i) hd
      _ ≤ 1 / 10 ^ 100 := by norm_num
  have ha₀ : |p' 0 - a₀| ≤ 1 / 10 ^ 100 := digits 0 a₀ (by
    rw [abs_le]
    simp only [T20.Numeric.seed, T20.Numeric.seedNum, T20.Numeric.seedDen, a₀, Matrix.cons_val]
    constructor <;> norm_num)
  have hb₀ : |p' 1 - b₀| ≤ 1 / 10 ^ 100 := digits 1 b₀ (by
    rw [abs_le]
    simp only [T20.Numeric.seed, T20.Numeric.seedNum, T20.Numeric.seedDen, b₀, Matrix.cons_val]
    constructor <;> norm_num)
  have hc₀ : |p' 2 - c₀| ≤ 1 / 10 ^ 100 := digits 2 c₀ (by
    rw [abs_le]
    simp only [T20.Numeric.seed, T20.Numeric.seedNum, T20.Numeric.seedDen, c₀, Matrix.cons_val]
    constructor <;> norm_num)
  have hE : E₀ = T20.e₀ := by norm_num [E₀, T20.e₀]
  refine ⟨p' 0, p' 1, p' 2, ha₀, hb₀, hc₀, fun x y z => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCriticalPoint_iff]
    constructor
    · intro h
      have e := huniq _ h
      exact ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rw [vec_eta]
      exact hcrit
  · rw [hX]
    refine ⟨⟨fun i => hconf.2 _, hconf.1.comp order.injective⟩, fun Y hY => ?_⟩
    obtain ⟨h₁, h₂⟩ := hmin Y ⟨hY.2, hY.1⟩
    rw [E_order, E_eq]
    refine ⟨h₁, h₂.trans ⟨?_, ?_⟩⟩
    · rintro ⟨U, σ, h⟩
      refine ⟨U, σ.trans order.symm, fun i => ?_⟩
      rw [h i]
      simp
    · rintro ⟨U, σ, h⟩
      exact ⟨U, σ.trans order, fun i => h i⟩
  · rw [hX]
    exact hasSymmetryGroupD3h hb hnear
  · exact isPolyhedron (coordinates_close ha₀ hb₀ hc₀)
  · rw [hX, E_order, hE]
    exact hE₁
  · rw [hX, E_order, hE]
    exact hE₂

end Thomson20

#print axioms Thomson20.thomson_20_points
