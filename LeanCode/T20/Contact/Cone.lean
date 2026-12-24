import T20.HullContactHit
import T20.Contact.Taxes
namespace T20.Counts
open T20.Inner CaseGeometry GeometryDiagonal
open scoped RealInnerProductSpace
noncomputable section

private theorem segment {x a b : ℝ} (hx : x ∈ Set.Icc (0.425:ℝ) 0.778)
    (l : 0 < a+b*0.425-0.425^2) (r : 0 < a+b*0.778-0.778^2) :
    0 < a+b*x-x^2 := by
  have le := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  rcases hx.1.eq_or_lt with e|p
  · rw [←e];exact l
  linarith only [le,mul_pos (sub_pos.mpr p) r,mul_nonneg (sub_nonneg.mpr hx.2) l.le]

private theorem lens_pos {x y z : ℝ} (hx : x∈Set.Icc (0.425:ℝ) 0.778)
    (hy : y∈Set.Icc (0.425:ℝ) 0.778) (hz : z∈Set.Icc (0.425:ℝ) 0.778) :
    0 < 1-x^2-y^2-z^2+2*x*y*z := by
  have line (s t : ℝ) (hs : s=0.425 ∨ s=0.778) (ht : t=0.425 ∨ t=0.778) :
      0 < 1-s^2-t^2+2*s*t*z-z^2 := by
    apply segment hz
    all_goals rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num
  have plane (s : ℝ) (hs : s=0.425 ∨ s=0.778) : 0 < 1-s^2-z^2+2*s*z*y-y^2 := by
    apply segment hy
    · linarith only [line s 0.425 hs (.inl rfl)]
    · linarith only [line s 0.778 hs (.inr rfl)]
  have t : 0 < 1-y^2-z^2+2*y*z*x-x^2 := by
    apply segment hx
    · linarith only [plane 0.425 (.inl rfl)]
    · linarith only [plane 0.778 (.inr rfl)]
  linarith only [t]

theorem triangle_ne {x y z : V} (ha : ‖x‖=1) (hb : ‖y‖=1) (hc : ‖z‖=1)
    (hx : ⟪x,y⟫∈Set.Icc (0.425:ℝ) 0.778) (hy : ⟪x,z⟫∈Set.Icc (0.425:ℝ) 0.778)
    (hz : ⟪y,z⟫∈Set.Icc (0.425:ℝ) 0.778) : sideMap x y z ≠ 0 := by
  change PhysicalFace.oriented x y z ≠ 0
  intro h
  have e := PhysicalFace.oriented_sq x y z ha hb hc
  rw [h] at e
  linarith only [e,lens_pos hx hy hz]

theorem empty_cone {x y z v : V} (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) (hv : ‖v‖=1)
    (hxy : 0.425 ≤ ⟪x,y⟫) (hxz : 0.425 ≤ ⟪x,z⟫) (hyz : 0.425 ≤ ⟪y,z⟫)
    (hvx : ⟪x,v⟫ ≤ 0.778) (hvy : ⟪y,v⟫ ≤ 0.778) (hvz : ⟪z,v⟫ ≤ 0.778)
    {p q r k : ℝ} (hp : 0≤p) (hq : 0≤q) (hr : 0<r)
    (hk : 0≤k) (he : p • x+q • y+r • z = k • v) : False := by
  let d := (p+q+r)⁻¹
  have pos := add_pos_of_nonneg_of_pos (add_nonneg hp hq) hr
  have dp : 0≤d := (inv_pos.mpr pos).le
  apply GeometryShortTriangle.empty hx hy hz hv hxy hxz hyz hvx hvy hvz (mul_nonneg dp hp)
    (mul_nonneg dp hq) (mul_nonneg dp hr.le) (by rw [←mul_add,←mul_add];exact inv_mul_cancel₀ pos.ne') (mul_nonneg dp hk)
  simpa only [smul_add,smul_smul] using congrArg (fun v:V => d • v) he

theorem weighted_arc {x y : V} {a b : ℝ} (ha : 0≤a) (hb : 0<b) :
    Crossing.arc x y (ArcPath.normRay (a • x + b • y)) := by
  have p := add_pos_of_nonneg_of_pos ha hb
  have e : (1+(a-b)/(a+b))/2=(a+b)⁻¹*a := by field_simp; ring
  have f : (1-(a-b)/(a+b))/2=(a+b)⁻¹*b := by field_simp; ring
  refine ⟨(a-b)/(a+b),abs_le.mpr ⟨(le_div_iff₀ p).mpr (by linarith),(div_le_iff₀ p).mpr (by linarith)⟩,?_⟩
  rw [blend,e,f,←smul_smul,←smul_smul,←smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
  let w := a • x+b • y
  change (a+b)⁻¹ • w=((a+b)⁻¹*‖w‖) • (‖w‖⁻¹ • w)
  by_cases h : w=0
  · simp [h]
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),mul_one]
#print axioms weighted_arc
#print axioms triangle_ne
end
end T20.Counts
