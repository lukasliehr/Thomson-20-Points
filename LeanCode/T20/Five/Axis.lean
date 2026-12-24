import T20.Five.Hit
import T20.GeometryPoleTwoResult
import T20.PhysicalOrientation
import T20.SepHarmonicBase
open scoped RealInnerProductSpace
namespace T20.Five
open CaseGeometry
noncomputable section

def normal (x y : V) : V :=
  !₂[x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]
theorem normal_dot (x y z : V) : ⟪normal x y,z⟫=PhysicalFace.oriented x y z := by
  simp [normal,Packed.inner_xyz,PhysicalFace.oriented]
  <;> ring
theorem normal_len (x y : V) (hx : ‖x‖=1) (hy : ‖y‖=1) : ‖normal x y‖^2=1-⟪x,y⟫^2 := by
  have h := congrArg₂ (· * ·) (Packed.unit_xyz hx) (Packed.unit_xyz hy)
  rw [←real_inner_self_eq_norm_sq,normal_dot]
  simp [PhysicalFace.oriented,normal,Packed.inner_xyz]
  <;> linarith only [h]

def mid (x y : V) := (1/2:ℝ) • (x+y)
def level (x y : V) := (1+⟪x,y⟫)/2
def axis (x y : V) := ‖normal x y‖⁻¹ • normal x y

theorem frame {x y : V} (hx : ‖x‖=1) (hy : ‖y‖=1) (h : ⟪x,y⟫ ∈ Set.Icc (0.355:ℝ) 0.445) :
    ‖axis x y‖=1 ∧ ⟪axis x y,x⟫=0 ∧ ⟪axis x y,y⟫=0 ∧
    ⟪mid x y,x⟫=level x y ∧ ⟪mid x y,y⟫=level x y := by
  have pos : 0 < ‖normal x y‖ := by
    nlinarith only [normal_len x y hx hy,norm_nonneg (normal x y),
      mul_self_le_mul_self (by linarith only [h.1] : 0≤⟪x,y⟫) h.2]
  unfold axis mid level
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  simp only [real_inner_smul_left,inner_add_left,normal_dot,real_inner_self_eq_norm_sq,hx,hy,one_pow,real_inner_comm y x]
  unfold PhysicalFace.oriented
  exact ⟨trivial,by ring,by ring,by ring,by ring⟩

theorem normal_gram {x y z : V} (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (h : ⟪x,y⟫∈Set.Icc (0.355:ℝ) 0.445) :
    ⟪axis x y,z⟫^2=1-⟪mid x y,z⟫^2/level x y-((⟪x,z⟫-⟪y,z⟫)/2)^2/(1-level x y) := by
  have d : 0 < 1-⟪x,y⟫^2 := by nlinarith only [mul_self_le_mul_self (by linarith only [h.1]:0≤⟪x,y⟫) h.2]
  rw [axis,real_inner_smul_left,normal_dot,mul_pow,inv_pow,normal_len x y hx hy,PhysicalFace.oriented_sq x y z hx hy hz]
  rw [mid,real_inner_smul_left,inner_add_left,level]
  have l : 0<1+⟪x,y⟫ := by linarith only [h.1]
  have r : 0<1-(1+⟪x,y⟫)/2 := by linarith only [h.2]
  have t : 0<1-⟪x,y⟫ := by linarith only [h.2]
  rw [show 1-(1+⟪x,y⟫)/2=(1-⟪x,y⟫)/2 by ring]
  field_simp
  <;> ring

theorem normal_floor {p m v g : ℝ} (hp : p ∈ Set.Icc (0.6775:ℝ) 0.7225)
    (hm : p≤m) (u : m≤0.765) (b : |v|≤0.778-m)
    (eq : g^2 = 1-m^2/p-v^2/(1-p)) : 0.365 ≤ |g| := by
  have q : m^2/p ≤ m^2/0.6775 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hp.1
  have r : v^2/(1-p) ≤ (0.778-m)^2/0.2775 := by
    have h : v^2≤(0.778-m)^2 := by nlinarith only [mul_self_le_mul_self (abs_nonneg _) b,sq_abs v]
    exact (div_le_div_of_nonneg_left (sq_nonneg v) (by norm_num : (0:ℝ)<0.2775)
      (by linarith only [hp.2] : 0.2775≤1-p)).trans
      (div_le_div_of_nonneg_right h (by norm_num))
  have hi : m^2/0.6775+(0.778-m)^2/0.2775 ≤ 1-0.365^2 := by
    have e := mul_nonneg (sub_nonneg.mpr (hp.1.trans hm)) (sub_nonneg.mpr u)
    norm_num at u e ⊢
    field_simp
    linarith only [e,u]
  exact (sq_le_sq₀ (by norm_num : (0:ℝ)≤0.365) (abs_nonneg _)).mp (by rw [sq_abs];linarith only [hi,q,r,eq])
#print axioms normal_gram
#print axioms normal_floor
end
end T20.Five
