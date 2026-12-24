import T20.CaseGeometry
import Mathlib.Tactic

namespace T20.CaseGeometry
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

/-- The sum of the m chosen unit vectors supplies the labelled common-neighbor
lower bound for any choices of valid lower sums, without a symmetry assumption. -/
theorem commonNeighborFloor {Y : Label → V} (hy : admissible Y) (i j : Label) (S : Finset Label)
    (hS : S.Nonempty) (v : Label → ℝ) (sumPos : 0 ≤ ∑ x ∈ S, v x)
    (hv : ∀ x ∈ S, v x ≤ product Y i x + product Y j x)
    (cap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → product Y x y ≤ 0.778) :
    (∑ x ∈ S,v x)^2 / (2*(S.card:ℝ)*(1+((S.card:ℝ)-1)*0.778)) - 1 ≤ product Y i j := by
  let w := ∑ x ∈ S,Y x
  have mpos : 1 ≤ (S.card:ℝ) := by exact_mod_cast hS.card_pos
  have dpos : 0 < 2*(S.card:ℝ)*(1+((S.card:ℝ)-1)*0.778) := by nlinarith only [mpos,sq_nonneg ((S.card:ℝ)-1)]
  have row (x) (hx : x ∈ S) : inner ℝ (Y x) w ≤ 1+((S.card:ℝ)-1)*0.778 := by
    have e := Finset.sum_erase_add S (fun y => inner ℝ (Y x) (Y y)) hx
    have sub : (∑ y ∈ S.erase x, inner ℝ (Y x) (Y y)) ≤ ∑ _y ∈ S.erase x, (0.778:ℝ) :=
      sum_le_sum fun y hy => cap x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
    have card : ((S.erase x).card:ℝ)+1 = S.card := by exact_mod_cast S.card_erase_add_one hx
    rw [real_inner_self_eq_norm_sq,hy.2 x] at e
    change inner ℝ (Y x) (∑ y ∈ S,Y y) ≤ _
    rw [inner_sum]
    simp only [sum_const,nsmul_eq_mul] at sub
    nlinarith only [e,sub,card]
  have ww : ‖w‖^2 ≤ (S.card:ℝ)*(1+((S.card:ℝ)-1)*0.778) := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (∑ x ∈ S,Y x) w ≤ _
    rw [sum_inner]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum row
  have sdot : ∑ x ∈ S,v x ≤ inner ℝ (Y i+Y j) w := by
    change _ ≤ inner ℝ (Y i+Y j) (∑ x ∈ S,Y x)
    simpa [inner_sum,inner_add_left,product] using sum_le_sum hv
  have sq := (sq_le_sq₀ sumPos (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (sdot.trans (real_inner_le_norm _ _))
  have hmul := mul_le_mul_of_nonneg_left ww (sq_nonneg ‖Y i+Y j‖)
  rw [mul_pow] at sq
  rw [norm_add_sq_real,hy.2 i,hy.2 j] at hmul
  change _ - 1 ≤ inner ℝ (Y i) (Y j)
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ dpos).mpr
  rw [norm_add_sq_real,hy.2 i,hy.2 j] at sq
  nlinarith only [sq,hmul]
end
end T20.CaseGeometry
