import T20.GeometryValRoots
import T20.Stationary

/-!
# Signed force terms in the histogram comparison

A directed term is one force at a row, dotted with a second row and
weighted by the coefficient for that ordered pair. At stationarity
these terms sum to zero for arbitrary weights. For a symmetric multiplier
the two coincident terms combine to (1+t) f(t) times the multiplier.
-/

noncomputable section
namespace T20.Rank
open Finset T20.Inner CAP.ThreePoint T20.Separation
open scoped RealInnerProductSpace

variable {Y : Config}

def mixedForce (Y : Config) (s : Products) : Triple :=
  fun i j k => if i = j then 0 else s i j * ⟪Y j, forceTerm (Y i) (Y k)⟫

theorem force_zero (hy : stationary Y) (s : Products) :
    sum3 (mixedForce Y s) = 0 :=
  sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
    have h : rowForce Y i = 0 := hy i
    by
      by_cases hij : i = j
      · simp [mixedForce,hij]
      · simp only [mixedForce, if_neg hij, ← mul_sum, ← inner_sum]
        simpa only [rowForce] using (show s i j * ⟪Y j,rowForce Y i⟫ = 0 by simp [h])

theorem mixed_eq (Y : Config) (s : Products) {i j k : I} (h : i ≠ j) :
    mixedForce Y s i j k =
      s i j * ((‖Y i - Y k‖⁻¹)^3 * (gram Y j k - gram Y i j * gram Y i k)) := by
  simp only [mixedForce, if_neg h, forceTerm, real_inner_smul_right, inner_sub_right, gram,
    real_inner_comm (Y i) (Y j)]
  ring

theorem self_force (Y : Config) (s : Products) (i j : I) : mixedForce Y s i j i = 0 := by
  simp [mixedForce,forceTerm]

theorem coincident (ha : admissible Y) (s : Products) {i j : I} (h : i ≠ j) :
    mixedForce Y s i j j = s i j * ((1 + gram Y i j) * ‖Y i - Y j‖⁻¹ / 2) :=
  have hn : ‖Y i - Y j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ha.1.ne h))
  have id : 1 - gram Y i j * gram Y i j = (1 + gram Y i j) * ‖Y i - Y j‖^2 / 2 := by
    rw [norm_sub_sq_real, ha.2, ha.2, gram]
    ring
  have h1 : gram Y j j = 1 := by simp [gram,ha.2]
  by
    rw [mixed_eq Y s h, h1, id]
    field_simp

theorem force_diagonal (ha : admissible Y) {s : Products} (hs : ∀ i j, s i j = s j i)
    {i j : I} (h : i ≠ j) :
    rootPair (mixedForce Y s) i j = s i j * (1 + gram Y i j) * ‖Y i - Y j‖⁻¹ := by
  have diag (r t) : mixedForce Y s r r t = 0 := by simp [mixedForce]
  rw [rootPair, coincident ha _ h, coincident ha _ h.symm, diag, diag,
    self_force, self_force, hs j i, norm_sub_rev (Y j) (Y i),
    show gram Y j i = gram Y i j from real_inner_comm _ _]
  ring

/-- Subtracting the directed force terms preserves positivity. -/
theorem corrected_pos (ha : admissible Y) (hy : stationary Y) (A : Roots) (s : Products) :
    0 ≤ rootConst (A.S Y - mixedForce Y s) + Inner.pairs (rootPair (A.S Y - mixedForce Y s)) +
      triples (rootMixed (A.S Y - mixedForce Y s)) :=
  have hs : sum3 (A.S Y - mixedForce Y s) = sum3 (A.S Y) - sum3 (mixedForce Y s) := by
    simp only [sum3, Pi.sub_apply, sum_sub_distrib]
  by
    rw [root_identity, hs, force_zero hy, sub_zero, ← root_identity]
    exact A.pos ha

end T20.Rank

