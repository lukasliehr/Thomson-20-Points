import T20.FaceEdgeControls
namespace T20.FaceEdge
open Finset
noncomputable section
def weight (u : ℝ) (j : Fin 7) : ℝ := (Nat.choose 6 j:ℝ)*u^j.val*(1-u)^(6-j.val)
theorem weight_nonneg (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) (j : Fin 7) : 0 ≤ weight u j := by
  have hu : 0 ≤ 1-u := sub_nonneg.mpr hi
  unfold weight; positivity
theorem weight_total (u : ℝ) : ∑ j, weight u j = 1 := by
  norm_num [weight,Fin.sum_univ_succ,Nat.choose]; ring
theorem weight_mean (u : ℝ) : ∑ j,weight u j * (j.val:ℝ) = 6*u := by
  norm_num [weight,Fin.sum_univ_succ,Nat.choose]; ring
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem monomial_interp (a b : ℚ) (u : ℝ) (k : Fin 7) :
    ∑ j : Fin 7, weight u j * (monomial a b k.val j.val:ℝ) =
    ((a:ℝ)+((b:ℝ)-a)*u)^k.val := by
  fin_cases k <;> norm_num [weight,monomial,Fin.sum_univ_succ,Finset.sum_range_succ,Nat.choose] <;> push_cast <;> ring

theorem column_interp (x : Fin 120) (l : Fin 11) (u : ℝ) :
    ∑ j : Fin 7, weight u j * (exactControl x j l:ℝ) =
    (scale x l:ℝ) * ∑ k : Fin 7,(powers l k:ℝ) *
        ((coord x l (left x):ℝ)+((coord x l (right x):ℝ)-(coord x l (left x):ℝ))*u)^k.val := by
  simp only [exactControl,Rat.cast_mul,Rat.cast_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← monomial_interp, mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => by ring
#print axioms column_interp
end
end T20.FaceEdge
