import T20.SepInitialBase
import T20.SepInitialNear
import T20.SepLeg1
import T20.SepLeg2
import T20.SepLeg3
import T20.SepLeg4
import T20.SepLeg5
import T20.SepLeg6
import T20.SepLeg9
import T20.SepLeg10
import T20.SepLeg11
import T20.SepLeg12
import T20.SepLeg15
noncomputable section
namespace T20.Separation
open scoped RealInnerProductSpace
open Finset T20.Rank.Zonal
abbrev initialH := T20.SepInitialBase.H
def gain : ℝ := (1415649957451/10000000000000)
def mean : ℝ := (8714597917773/10000000000000)
variable {Y : Config}

theorem gram_chord (hy : admissible Y) (i j : Fin 20) :
    gram Y i j = 1 - ‖Y i - Y j‖^2 / 2 := by
  rw [gram, norm_sub_sq_real, hy.2, hy.2]
  ring

theorem pair_base (hy : admissible Y) {i j : Fin 20} (hij : i ≠ j) : initialH (gram Y i j) ≤ ‖Y i-Y j‖⁻¹ := by
  have hb := T20.SepInitialBase.proven (x:=‖Y i-Y j‖/2) (by positivity) (by linarith [norm_sub_le (Y i) (Y j),hy.2 i,hy.2 j])
  norm_num only [div_one,zero_div,add_zero] at hb
  rw [show 2*(‖Y i-Y j‖/2) = ‖Y i-Y j‖ by ring,←gram_chord hy,mul_comm] at hb
  simpa only [one_div] using (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij)))).mpr hb
theorem pair_near (hy : admissible Y) {i j : Fin 20} (hij : i ≠ j) (hi : 0.85 ≤ gram Y i j) : initialH (gram Y i j) + gain ≤ ‖Y i-Y j‖⁻¹ := by
  have hd : ‖Y i-Y j‖ ≤ ((684653197/1250000000):ℝ) := le_of_sq_le_sq (by nlinarith [gram_chord hy i j]) (by norm_num)
  have hb := T20.SepInitialNear.proven (x:=‖Y i-Y j‖/(684653197/1250000000)) (by positivity) ((div_le_one (by norm_num)).mpr hd)
  rw [show (684653197/1250000000)*(‖Y i-Y j‖/(684653197/1250000000)) = ‖Y i-Y j‖ by ring,←gram_chord hy,mul_comm] at hb
  change T20.SepInitialNear.H (gram Y i j) + gain ≤ _
  simpa only [one_div,gain] using (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij)))).mpr hb
def leftover (Y : Config) (i j : Fin 20) : ℝ :=
  ‖Y i - Y j‖⁻¹ - initialH (gram Y i j) + if i = j then initialH 1 else 0

theorem leftover_nonneg (hy : admissible Y) (i j : Fin 20) : 0 ≤ leftover Y i j := by
  by_cases h : i = j
  · simp [leftover, h, gram, hy.2]
  · simpa [leftover, h] using sub_nonneg.mpr (pair_base hy h)

theorem leftover_total (hy : admissible Y) {i j : Fin 20} (hij : i ≠ j)
    (hij' : 0.85 ≤ gram Y i j) :
    2*gain ≤ ∑ k, ∑ l, leftover Y k l := by
  have row (a b : Fin 20) (hne : a ≠ b) (hg : 0.85 ≤ gram Y a b) :
      gain ≤ ∑ l, leftover Y a l :=
    le_trans (by simpa [leftover, hne] using (le_sub_iff_add_le'.mpr (pair_near hy hne hg)))
      (single_le_sum (f := leftover Y a) (fun l _ => leftover_nonneg hy a l) (mem_univ b))
  calc
    _ = gain + gain := two_mul _
    _ ≤ (∑ l, leftover Y i l) + ∑ l, leftover Y j l :=
      add_le_add (row i j hij hij')
        (row j i hij.symm (hij'.trans_eq (real_inner_comm (Y j) (Y i))))
    _ = ∑ k ∈ ({i,j} : Finset (Fin 20)), ∑ l, leftover Y k l := (sum_pair (f := fun k => ∑ l, leftover Y k l) hij).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun k _ _ => sum_nonneg fun l _ => leftover_nonneg hy k l)

theorem leftover_sum (Y : Config) : (∑ k, ∑ l, leftover Y k l) =
    2*energy Y - (∑ k, ∑ l, initialH (gram Y k l)) + 20*initialH 1 := by
  simp [leftover, sum_add_distrib, sum_sub_distrib, ← twice_energy]

theorem minorant_lower {Y : Config}
    (hk : PosKernel (fun i j => initialH (gram Y i j) - mean)) :
    400*mean ≤ ∑ k, ∑ l, initialH (gram Y k l) := by
  have h := hk (fun _ => 1)
  simp [sum_sub_distrib] at h
  linarith only [h]


theorem exclusion_margin :
    2*150.881568334 - 400*mean + 20*initialH 1 < 2*gain := by
  norm_num [initialH, T20.SepInitialBase.H, mean, gain]

theorem initial_bound (hy : admissible Y)
    (hk : PosKernel (fun i j => initialH (gram Y i j) - mean))
    (hu : energy Y ≤ 150.881568334) (i j : Fin 20) (hij : i ≠ j) : gram Y i j < 0.85 :=
  lt_of_not_ge fun he => by
    linarith only [hu, exclusion_margin, leftover_total hy hij he, leftover_sum Y, minorant_lower hk]

theorem initial_formula (t : ℝ) : initialH t-mean = (1252764740751/2000000000000) * leg1.val t + (4136488560861/10000000000000) * leg2.val t + (2454974273641/10000000000000) * leg3.val t + (1256471239927/10000000000000) * leg4.val t + (63462696491/1250000000000) * leg5.val t + (31726169137/2500000000000) * leg6.val t + (26571832727/10000000000000) * leg9.val t + (17233280363/5000000000000) * leg10.val t + (4505901239/2000000000000) * leg11.val t + (6974325557/10000000000000) * leg12.val t + (78098287/2500000000000) * leg15.val t := by norm_num [initialH,T20.SepInitialBase.H,mean,Formula.val,eval,leg1, leg2, leg3, leg4, leg5, leg6, leg9, leg10, leg11, leg12, leg15] <;> ring
theorem initial_psd {Y : Config} (hy : admissible Y) : PosKernel (fun i j => initialH (gram Y i j)-mean) := ((((((((((((Formula.psd leg1_ok hy).scale (by norm_num : (0:ℝ)≤(1252764740751/2000000000000))).add ((Formula.psd leg2_ok hy).scale (by norm_num : (0:ℝ)≤(4136488560861/10000000000000)))).add ((Formula.psd leg3_ok hy).scale (by norm_num : (0:ℝ)≤(2454974273641/10000000000000)))).add ((Formula.psd leg4_ok hy).scale (by norm_num : (0:ℝ)≤(1256471239927/10000000000000)))).add ((Formula.psd leg5_ok hy).scale (by norm_num : (0:ℝ)≤(63462696491/1250000000000)))).add ((Formula.psd leg6_ok hy).scale (by norm_num : (0:ℝ)≤(31726169137/2500000000000)))).add ((Formula.psd leg9_ok hy).scale (by norm_num : (0:ℝ)≤(26571832727/10000000000000)))).add ((Formula.psd leg10_ok hy).scale (by norm_num : (0:ℝ)≤(17233280363/5000000000000)))).add ((Formula.psd leg11_ok hy).scale (by norm_num : (0:ℝ)≤(4505901239/2000000000000)))).add ((Formula.psd leg12_ok hy).scale (by norm_num : (0:ℝ)≤(6974325557/10000000000000)))).add ((Formula.psd leg15_ok hy).scale (by norm_num : (0:ℝ)≤(78098287/2500000000000)))).congr (fun i j => initial_formula (gram Y i j))
theorem cap085 {Y : Config} (hy : admissible Y) (hu : energy Y ≤ 150.881568334) (i j : Fin 20) (hij : i ≠ j) : gram Y i j < 0.85 := initial_bound hy (initial_psd hy) hu i j hij
#print axioms cap085
end T20.Separation
end
