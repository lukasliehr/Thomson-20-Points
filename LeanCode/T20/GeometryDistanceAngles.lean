import T20.GeometryDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Real
noncomputable section
namespace T20.GeometryDistance

theorem rounded_cos (u v : ℚ) (hu : u ∈ Set.Icc (0:ℚ) 1) (hv : v ∈ Set.Icc (0:ℚ) 1) :
    ((u*v-rootUp ((1-u^2)*(1-v^2)) : ℚ) : ℝ) ≤ cos (arccos u+arccos v) ∧
      cos (arccos u+arccos v) ≤ ((u*v-root ((1-u^2)*(1-v^2)) : ℚ) : ℝ) := by
  have a : 0 ≤ 1-u^2 := by nlinarith only [mul_self_le_mul_self hu.1 hu.2]
  have b : 0 ≤ 1-v^2 := by nlinarith only [mul_self_le_mul_self hv.1 hv.2]
  let q := (1-u^2)*(1-v^2)
  have hq : 0 ≤ q := mul_nonneg a b
  have h := root_enclosure hq
  have hl : (root q:ℝ) ≤ √(q:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast h.2.1)
  have hh : √(q:ℝ) ≤ (rootUp q:ℝ) := Real.sqrt_le_iff.mpr
    ⟨by exact_mod_cast (show (0:ℚ) ≤ rootUp q by unfold rootUp; linarith only [h.1,show (0:ℚ) ≤ 1/unit by norm_num [unit]]),
      by exact_mod_cast h.2.2.le⟩
  have e : √(q:ℝ) = √(1-(u:ℝ)^2)*√(1-(v:ℝ)^2) := by
    dsimp [q]
    push_cast
    exact Real.sqrt_mul (by exact_mod_cast a) _
  rw [cos_add,cos_arccos (by exact_mod_cast (show (-1:ℚ) ≤ u by linarith [hu.1])) (by exact_mod_cast hu.2),
    cos_arccos (by exact_mod_cast (show (-1:ℚ) ≤ v by linarith [hv.1])) (by exact_mod_cast hv.2),
    sin_arccos,sin_arccos,← e]
  change ((u*v-rootUp q:ℚ):ℝ) ≤ _ ∧ _ ≤ ((u*v-root q:ℚ):ℝ)
  push_cast
  exact ⟨sub_le_sub_left hh _,sub_le_sub_left hl _⟩

def extra (t m : ℚ) (j : Fin 130) : Prop :=
  let x : ℚ := 0.765+(0.778-0.765)*(j.val+1)/130
  let y : ℚ := 0.765-(0.778-0.765)*j.val/130
  0 < a t m x ∧ 0 < a t m y ∧ c x ≤ 1 ∧ c y ≤ 1
instance (t m : ℚ) (j : Fin 130) : Decidable (extra t m j) := by unfold extra; infer_instance
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem extra1 : ∀ i, extra (-0.428) (-0.04) i := by decide +kernel
theorem extra2 : ∀ i, extra (-0.805) (-0.428) i := by decide +kernel

theorem angle_comparison {t m : ℚ} {j : Fin 130} (h : cell t m j) (f : extra t m j) :
    let x : ℚ := 0.765+(0.778-0.765)*(j.val+1)/130
    let y : ℚ := 0.765-(0.778-0.765)*j.val/130
    arccos (c x)+arccos (c y) < arccos (a t m x)+arccos (a t m y) := by
  intro x y
  let v := a t m x
  let w := a t m y
  change |v|<1 ∧ |w|<1 ∧ 0<c x ∧ 0<c y ∧ sumCos v w < _ at h
  change 0<v ∧ 0<w ∧ c x≤1 ∧ c y≤1 at f
  obtain ⟨hv,hw,hx,hy,hs⟩ := h
  have vhi := (abs_lt.mp hv).2
  have whi := (abs_lt.mp hw).2
  have hn : sumCos v w = v*w-root ((1-v^2)*(1-w^2)) := by
    simp [sumCos, not_le.mpr (max_lt vhi whi), not_le.mpr (show (-1:ℚ)<min v w by exact lt_min (by linarith [f.1]) (by linarith [f.2.1])),
      not_le.mpr (add_pos f.1 f.2.1)]
  rw [hn] at hs
  change v*w-root ((1-v^2)*(1-w^2)) < c x*c y-rootUp ((1-(c x)^2)*(1-(c y)^2)) at hs
  have hl := (rounded_cos v w ⟨f.1.le,vhi.le⟩ ⟨f.2.1.le,whi.le⟩).2
  have hu := (rounded_cos (c x) (c y) ⟨hx.le,f.2.2.1⟩ ⟨hy.le,f.2.2.2⟩).1
  have hcast := (Rat.cast_lt (K:=ℝ)).mpr hs
  have hh := hl.trans_lt (hcast.trans_le hu)
  apply lt_of_not_ge
  intro hf
  have hpi : arccos (c x)+arccos (c y) ≤ π := by
    linarith only [arccos_le_pi_div_two.mpr (by exact_mod_cast hx.le : (0:ℝ) ≤ (c x:ℝ)),
      arccos_le_pi_div_two.mpr (by exact_mod_cast hy.le : (0:ℝ) ≤ (c y:ℝ))]
  exact (not_lt_of_ge (cos_le_cos_of_nonneg_of_le_pi (add_nonneg (arccos_nonneg _) (arccos_nonneg _)) hpi hf)) hh
end T20.GeometryDistance
