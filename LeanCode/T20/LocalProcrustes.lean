import T20.LocalAlign

/-! A12. Two estimates for the squared distance of Gram matrices.
The first bound and the bilinear rearrangement are adapted from Lean4CAP
N11/Analytic/Procrustes.lean at f307423. The second keeps the sharp linear term.
-/
noncomputable section
namespace T20.Local.Align
open Finset

def dot (x y : Fin 3 → ℝ) := ∑ k, x k * y k

/-- The difference of two configurations. -/
def dsub (y p : Fin 20 → Fin 3 → ℝ) : Fin 20 → Fin 3 → ℝ := fun i k => y i k - p i k

/-- **A rearrangement of a sum of products of inner products.** -/
theorem bilin (A B C D : Fin 20 → Fin 3 → ℝ) :
    ∑ i, ∑ j, dot (A i) (B j) * dot (C i) (D j)
      = ∑ k, ∑ l, (∑ i, A i k * C i l) * (∑ j, B j k * D j l) := by
  have e1 : ∀ i j, dot (A i) (B j) * dot (C i) (D j)
      = ∑ k, ∑ l, A i k * C i l * (B j k * D j l) := by
    intro i j
    unfold dot
    rw [Finset.sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have e2 : ∀ k l, (∑ i, A i k * C i l) * (∑ j, B j k * D j l)
      = ∑ i, ∑ j, A i k * C i l * (B j k * D j l) := fun k l => Finset.sum_mul_sum _ _ _ _
  simp only [e1, e2]
  conv_lhs => enter [2, i]; rw [sum_comm]
  exact sum_comm.trans (sum_congr rfl fun k _ =>
    (sum_congr rfl fun i _ => sum_comm).trans sum_comm)

theorem dot_sub_expand (p y : Fin 20 → Fin 3 → ℝ) (i j : Fin 20) :
    dot (y i) (y j) - dot (p i) (p j) = dot (p i) (dsub y p j) + dot (dsub y p i) (p j)
      + dot (dsub y p i) (dsub y p j) := by
  unfold dsub
  simp only [dot, Fin.sum_univ_three]
  ring

/-- **The inequality of Procrustes type.** -/
theorem procrustes (p y : Fin 20 → Fin 3 → ℝ)
    (hsym : ∀ k l, ∑ i, y i k * p i l = ∑ i, y i l * p i k)
    (hpsd : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * ∑ i, y i k * p i l) :
    2 / 3 * ∑ i, ∑ j, dot (p i) (dsub y p j) ^ 2
      ≤ ∑ i, ∑ j, (dot (y i) (y j) - dot (p i) (p j)) ^ 2 ∧
    2 * (∑ i, ∑ j, dot (p i) (dsub y p j) ^ 2) -
      (∑ i, ∑ j, dot (dsub y p i) (dsub y p j) ^ 2)
      ≤ ∑ i, ∑ j, (dot (y i) (y j) - dot (p i) (p j)) ^ 2 := by
  set d := dsub y p with hd
  -- the matrices
  set N : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, d i k * d i l with hN
  set T : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, d i k * p i l with hT
  set R : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, p i k * p i l with hR
  have hS : ∀ k l, ∑ i, y i k * p i l = T k l + R k l := by
    intro k l
    rw [hT, hR, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hd]
    unfold dsub
    ring
  have hTs : ∀ k l, T l k = T k l := by
    intro k l
    have h1 := hsym k l
    rw [hS, hS] at h1
    have h2 : R k l = R l k := by
      rw [hR]
      exact sum_congr rfl fun i _ => by ring
    linarith
  -- the six sums
  have s1 : ∑ i, ∑ j, dot (p i) (d j) * dot (p i) (d j)
      = ∑ k, ∑ l, R k l * N k l := bilin p d p d
  have s2 : ∑ i, ∑ j, dot (d i) (p j) * dot (d i) (p j)
      = ∑ k, ∑ l, N k l * R k l := bilin d p d p
  have s3 : ∑ i, ∑ j, dot (d i) (d j) * dot (d i) (d j)
      = ∑ k, ∑ l, N k l * N k l := bilin d d d d
  have s4 : ∑ i, ∑ j, dot (p i) (d j) * dot (d i) (p j)
      = ∑ k, ∑ l, T l k * T k l := by
    rw [bilin p d d p]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hT]
    simp only
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have s5 : ∑ i, ∑ j, dot (p i) (d j) * dot (d i) (d j)
      = ∑ k, ∑ l, T l k * N k l := by
    rw [bilin p d d d]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hT]
    simp only
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have s6 : ∑ i, ∑ j, dot (d i) (p j) * dot (d i) (d j)
      = ∑ k, ∑ l, N k l * T l k := by
    rw [bilin d p d d]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hT]
    simp only
    congr 1
    exact sum_congr rfl fun j _ => by ring
  -- the left side
  have hL : ∑ i, ∑ j, (dot (y i) (y j) - dot (p i) (p j)) ^ 2
      = ∑ k, ∑ l,
          (2 * R k l * N k l + N k l * N k l + 2 * T k l * T k l + 4 * T k l * N k l) := by
    have e : ∀ i j, (dot (y i) (y j) - dot (p i) (p j)) ^ 2
        = dot (p i) (d j) * dot (p i) (d j) + dot (d i) (p j) * dot (d i) (p j) + dot (d i) (d j) * dot (d i) (d j)
          + 2 * (dot (p i) (d j) * dot (d i) (p j)) + 2 * (dot (p i) (d j) * dot (d i) (d j))
          + 2 * (dot (d i) (p j) * dot (d i) (d j)) := by
      intro i j
      rw [dot_sub_expand p y i j]
      ring
    simp only [e, sum_add_distrib, ← Finset.mul_sum]
    rw [s1, s2, s3, s4, s5, s6]
    simp only [Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    rw [hTs k l]
    ring
  -- positivity of `∑ N S`
  have hNS : 0 ≤ ∑ k, ∑ l, N k l * (T k l + R k l) := by
    have e : ∑ k, ∑ l, N k l * (T k l + R k l)
        = ∑ i, ∑ k, ∑ l, d i k * d i l * ∑ j, y j k * p j l := by
      symm
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [hS, hN]
      simp only
      rw [Finset.sum_mul]
    rw [e]
    exact sum_nonneg fun i _ => hpsd (d i)
  have hRN : ∑ k, ∑ l, R k l * N k l
      = ∑ i, ∑ j, dot (p i) (d j) ^ 2 := by
    rw [← s1]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have key : ∑ k, ∑ l,
        (2 * R k l * N k l + N k l * N k l + 2 * T k l * T k l + 4 * T k l * N k l)
      = ∑ k, ∑ l, ((N k l + 4 / 3 * T k l) ^ 2 + 2 / 9 * T k l ^ 2)
        + 4 / 3 * ∑ k, ∑ l, N k l * (T k l + R k l)
        + 2 / 3 * ∑ k, ∑ l, R k l * N k l := by
    simp only [Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have hsq : 0 ≤ ∑ k, ∑ l, ((N k l + 4 / 3 * T k l) ^ 2 + 2 / 9 * T k l ^ 2) :=
    sum_nonneg fun k _ => sum_nonneg fun l _ => by positivity
  refine ⟨?_, ?_⟩
  · rw [hL, key, hRN]
    linarith
  · rw [hL, ← hRN, show (∑ i, ∑ j, dot (d i) (d j) ^ 2) =
        ∑ k, ∑ l, N k l * N k l from by simpa only [sq] using s3]
    simp only [Finset.mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun k _ => sum_le_sum fun l _ => by
      nlinarith only [sq_nonneg (T k l + N k l)]

end T20.Local.Align
