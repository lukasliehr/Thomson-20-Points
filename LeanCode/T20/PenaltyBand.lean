import T20.PenaltyRadius
import T20.FrameModel
import T20.CandidateStationary
namespace T20.Local
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace

/-- Every individually labelled off-diagonal product changes by less than the
0.200 allowance after the first reference penalty. -/
theorem reference_band (Y : Config) (hy : admissible Y) (coarse : gramDistance Y Numeric.referenceConfig < 0.342791)
    (p : Fin 3 → ℝ) (crit : critical p) (near : ∀ i, |p i-Numeric.seed i| ≤ 1/(10:ℝ)^104)
    {i j : Fin 20} (ij : i < j) :
    |inner ℝ (Y i) (Y j)-inner ℝ (Numeric.referenceConfig i) (Numeric.referenceConfig j)| < 0.199 := by
  let X := conf p
  have box : CandidateBox p := ⟨crit.1,crit.2.1,crit.2.2.1⟩
  have hx := conf_admissible p box
  have tr := dist_triangle (gramVector Y) (gramVector Numeric.referenceConfig) (gramVector X)
  simp only [dist_eq_norm] at tr
  rw [norm_sub_rev (gramVector Numeric.referenceConfig) (gramVector X)] at tr
  change gramDistance Y X ≤ gramDistance Y Numeric.referenceConfig + gramDistance X Numeric.referenceConfig at tr
  have small : gramDistance Y X < 0.342794 := by linarith [reference_gap p near]
  have full : (∑ a,∑ b,(inner ℝ (Y a) (Y b)-inner ℝ (X a) (X b))^2) ≤ 2*(0.342794:ℝ)^2 := by
    rw [full_gram_sq Y X hy hx]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr small.le) (by norm_num)
  obtain ⟨Q,_,hD⟩ := alignment_band (frame_candidate p box) full
  let Z := Q ∘ Y
  let d := Z-X
  have combined : ‖d i‖^2+‖d j‖^2 ≤ ∑ a, ‖d a‖^2 := by
    have h := sum_le_univ_sum_of_nonneg (s := ({i,j}:Finset (Fin 20))) (f := fun k => ‖d k‖^2) fun _ => sq_nonneg _
    simpa [Finset.sum_pair ij.ne] using h
  have smallpair : ‖d i‖+‖d j‖ < 0.198 := by
    by_contra! hn
    have h2 := (sq_le_sq₀ (by norm_num : (0:ℝ)≤0.198) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
    change (∑ a, ‖d a‖^2) ≤ 0.019 at hD
    nlinarith only [h2,sq_nonneg (‖d i‖-‖d j‖),combined,hD]
  have zd (k) : ‖Z k‖ = 1 := (Q.norm_map (Y k)).trans (hy.2 k)
  have e : inner ℝ (Y i) (Y j) - inner ℝ (X i) (X j) =
      inner ℝ (d i) (Z j)+inner ℝ (X i) (d j) := by
    change _ = inner ℝ (Z i-X i) (Z j)+inner ℝ (X i) (Z j-X j)
    rw [inner_sub_left,inner_sub_right]
    change _ = inner ℝ (Q (Y i)) (Q (Y j)) - _ + (_ - _)
    rw [Q.inner_map_map]; ring
  have innerbound : |inner ℝ (Y i) (Y j)-inner ℝ (X i) (X j)| < 0.198 := by
    rw [e]
    calc
      _ ≤ |inner ℝ (d i) (Z j)| + |inner ℝ (X i) (d j)| := abs_add_le ..
      _ ≤ _ := add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ < _ := by rw [zd,(hx.2 i),mul_one,one_mul]; exact smallpair
  have err := (Numeric.product_at_root near i j ij).1
  have add := abs_sub_le (inner ℝ (Y i) (Y j)) (inner ℝ (X i) (X j))
    (inner ℝ (Numeric.referenceConfig i) (Numeric.referenceConfig j))
  linarith only [innerbound,err,add]
#print axioms reference_band
end
end T20.Local
