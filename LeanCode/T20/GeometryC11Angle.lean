import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

open Real Set
noncomputable section
namespace T20.GeometryC11Angle

private theorem acos_concave : ConcaveOn ℝ (Icc (0:ℝ) 1) arccos := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have interval (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : arccos v ∈ Icc (-(π/2)) (π/2) :=
    ⟨(by linarith [arccos_nonneg v,pi_pos]), arccos_le_pi_div_two.mpr hv.1⟩
  have h := strictConcaveOn_cos_Icc.concaveOn.2 (interval x hx) (interval y hy) ha hb hab
  simp only [smul_eq_mul,cos_arccos (by linarith [hx.1] : -1≤x) hx.2,
    cos_arccos (by linarith [hy.1] : -1≤y) hy.2] at h
  have h0 : 0≤a*arccos x+b*arccos y := add_nonneg (mul_nonneg ha (arccos_nonneg _)) (mul_nonneg hb (arccos_nonneg _))
  have hπ : a*arccos x+b*arccos y ≤ π := by
    nlinarith only [mul_le_mul_of_nonneg_left (arccos_le_pi x) ha,mul_le_mul_of_nonneg_left (arccos_le_pi y) hb,congrArg (· * π) hab]
  exact (arccos_cos h0 hπ) ▸ arccos_le_arccos h

private def extra (x : ℝ) := π/2-x-arccos x
private theorem extra_convex : ConvexOn ℝ (Icc (0:ℝ) 1) extra := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have h := acos_concave.2 hx hy ha hb hab
  simp only [smul_eq_mul,extra] at h ⊢
  linarith only [h,congrArg (· * π) hab]

private theorem extra_mono : MonotoneOn extra (Icc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · unfold extra
    fun_prop
  · intro x hx
    have hx' : x∈Ioo (0:ℝ) 1 := by simpa using hx
    exact (((hasDerivAt_const x (π/2)).sub (hasDerivAt_id' x)).sub
      (hasDerivAt_arccos (by linarith [hx'.1]) (by linarith [hx'.2]))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x∈Ioo (0:ℝ) 1 := by simpa using hx
    have hd : 0<1-x^2 := by nlinarith only [mul_self_lt_mul_self hx'.1.le hx'.2]
    have hr : Real.sqrt (1-x^2) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [sq_nonneg x]⟩
    have differential := ((hasDerivAt_const x (π/2)).sub (hasDerivAt_id' x)).sub
      (hasDerivAt_arccos (by linarith [hx'.1]) (by linarith [hx'.2]))
    change 0≤deriv extra x
    rw [show deriv extra x = _ from differential.deriv]
    have hb : 1≤1/Real.sqrt (1-x^2) := (one_le_div (Real.sqrt_pos.mpr hd)).mpr hr
    linarith only [hb]

def angle (x : ℝ) := π/2-x-extra (max 0 x)

theorem negative {x : ℝ} (hx : x≤0) : angle x = π/2-x := by simp [angle,max_eq_left hx,extra]
theorem positive {x : ℝ} (hx : 0≤x) : angle x=arccos x := by rw [angle,max_eq_right hx,extra]; ring

theorem concave : ConcaveOn ℝ (Iic (1:ℝ)) angle := by
  refine ⟨convex_Iic _,?_⟩
  intro x hx y hy a b ha hb hab
  change x≤1 at hx
  change y≤1 at hy
  let X := max 0 x
  let Y := max 0 y
  have hX : X∈Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le (by norm_num) hx⟩
  have hY : Y∈Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le (by norm_num) hy⟩
  have hcomb := (convex_Icc (0:ℝ) 1) hX hY ha hb hab
  have hm : max 0 (a*x+b*y) ≤ a*X+b*Y := max_le hcomb.1 (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ha) (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  have hh := extra_mono (a:=max 0 (a*x+b*y)) (b:=a*X+b*Y) ⟨le_max_left _ _,hm.trans hcomb.2⟩ hcomb hm
  have he := extra_convex.2 hX hY ha hb hab
  change a*angle x+b*angle y ≤ angle (a*x+b*y)
  unfold angle
  change a*(π/2-x-extra X)+b*(π/2-y-extra Y) ≤ _
  simp only [smul_eq_mul] at he
  linarith only [he,hh,congrArg (· * π) hab]

theorem below {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) : angle x ≤ arccos x := by
  by_cases hp : 0≤x
  · exact (positive hp).le
  · have h := extra_mono (a:=0) (b:=-x) (by norm_num) ⟨by linarith,by linarith [hx.1]⟩ (by linarith)
    rw [negative (by linarith)]
    simp [extra,arccos_neg] at h
    linarith only [h]

theorem decreases : AntitoneOn angle (Iic (1:ℝ)) := by
  intro x hx y hy hxy
  have ix z (hz : z≤1) : max (0:ℝ) z∈Icc 0 1 := ⟨le_max_left _ _,max_le (by norm_num) hz⟩
  have h := extra_mono (ix _ hx) (ix _ hy) (max_le_max_left 0 hxy)
  unfold angle
  linarith only [h,hxy]
/-- Each accepted Bernstein coefficient supplies its own angle credit.
The envelope is valid even if some coefficient is below minus one. -/
theorem angular_credit {ι : Type*} (s : Finset ι) (w C : ι→ℝ) (hw : ∀ i∈s,0≤w i)
    (hs : ∑ i∈s,w i=1) (hC : ∀ i∈s,C i≤1) {x : ℝ} (hx : x∈Icc (-1:ℝ) 1)
    (hb : x≤∑ i∈s,w i*C i) : (∑ i∈s,w i*angle (C i)) ≤ arccos x := by
  have hmean : (∑ i∈s,w i*C i)≤1 := by
    calc
      _ ≤ ∑ i∈s,w i*1 := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hC i hi) (hw i hi)
      _ = 1 := by simpa using hs
  exact (concave.le_map_sum hw hs hC).trans ((decreases hx.2 hmean hb).trans (below hx))
#print axioms angular_credit
end T20.GeometryC11Angle
