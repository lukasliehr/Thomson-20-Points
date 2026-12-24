import T20.HarmonicPrice

namespace T20.Harmonic
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace
def pairs (f : Fin 20 → Fin 20 → ℝ) := ∑ i, ∑ j, if i<j then f i j else 0

theorem subtract_kernels (Y : Config) (hy : admissible Y) (ranks : Fin 6 → ℕ)
    (A : (k : Fin 6) → Fin (ranks k) → Fin 20 → ℝ) (price : Fin 20 → Fin 20 → ℝ)
    (hprice : ∀ i j, i<j → price i j ≤ ‖Y i-Y j‖⁻¹ - 2*bandKernel Y ranks A i j) :
    -(∑ i, ∑ k, gram (A k) i i) + pairs price ≤ energy Y := by
  let K := bandKernel Y ranks A
  have symm (i j : Fin 20) : K i j = K j i := by
    apply sum_congr rfl
    intro k _
    have dot : dot3 (Y i) (Y j) = dot3 (Y j) (Y i) := by simp only [dot3_inner,real_inner_comm (Y i) (Y j)]
    have g : gram (A k) i j = gram (A k) j i := sum_congr rfl fun r _ => mul_comm _ _
    rw [dot,g]
  have diag (i : Fin 20) : K i i = ∑ k, gram (A k) i i := by
    apply sum_congr rfl
    intro k _
    have dot : dot3 (Y i) (Y i) = 1 := by rw [dot3_inner,real_inner_self_eq_norm_sq,hy.2]; norm_num
    rw [dot,leg_one _ (by have := k.isLt; omega),mul_one]
  have ordered : (∑ i, ∑ j, K i j) = (∑ i, ∑ k, gram (A k) i i) + 2*pairs K := by
    rw [sum_diag_cross univ K]
    simp only [diag]
    congr 1
    unfold pairs
    simp only [mul_sum,mul_ite,mul_zero]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases lt : i<j
      · simp only [if_pos lt, two_mul, symm j i]
      · simp only [if_neg lt]
  have hK := harmonic_budget Y hy ranks A
  change 0 ≤ ∑ i, ∑ j, K i j at hK
  rw [ordered] at hK
  have hp : pairs price + 2*pairs K ≤ energy Y := by
    unfold pairs energy
    simp only [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases lt : i<j
    · simp only [if_pos lt]
      exact (le_sub_iff_add_le.mp (hprice i j lt))
    · simp [lt]
  linarith
#print axioms subtract_kernels
end
end T20.Harmonic
