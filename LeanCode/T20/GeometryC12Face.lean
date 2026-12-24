import T20.GeometryC12Weights
import T20.SepHarmonicBase

open scoped RealInnerProductSpace
noncomputable section
namespace T20.GeometryC12Weights

theorem gram3 (x y z : V) :
    0 ≤ ⟪x,x⟫*⟪y,y⟫*⟪z,z⟫ + 2*⟪x,y⟫*⟪y,z⟫*⟪x,z⟫ -
        ⟪x,x⟫*⟪y,z⟫^2-⟪y,y⟫*⟪x,z⟫^2-⟪z,z⟫*⟪x,y⟫^2 := by
  simp only [Packed.inner_xyz]
  nlinarith only [sq_nonneg (x 0*(y 1*z 2-y 2*z 1)+x 1*(y 2*z 0-y 0*z 2)+x 2*(y 0*z 1-y 1*z 0))]

def defect (h t u v : ℝ) :=
  1+2*t*u*v-t^2-u^2-v^2-2*h^2/(1-h^2)*(1-t)*(1-u)*(1-v)

/-- Every triangle in a common unit supporting plane at height at least h
provides the determinant slack used by the V16 face weights. -/
theorem supporting_defect {a b c n : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hn : ‖n‖=1)
    {h s : ℝ} (hh : h∈Set.Ico (0:ℝ) 1) (hs : h≤s)
    (A : ⟪n,a⟫=s) (B : ⟪n,b⟫=s) (C : ⟪n,c⟫=s) :
    0≤defect h ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ := by
  let d := s-Real.sqrt (s^2-h^2)
  have hd : 2*s*d-d^2=h^2 := by
    unfold d
    nlinarith only [Real.sq_sqrt (show 0≤s^2-h^2 by nlinarith only [mul_self_le_mul_self hh.1 hs])]
  have e {x y : V} (ex : ⟪n,x⟫=s) (ey : ⟪n,y⟫=s) :
      ⟪x-d • n,y-d • n⟫ = ⟪x,y⟫-h^2 := by
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq n,real_inner_comm n x,ex,ey,hn]
    linarith only [hd]
  have hv := gram3 (a-d • n) (b-d • n) (c-d • n)
  rw [e A A,e B B,e C C,e A B,e B C,e A C,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,ha,hb,hc] at hv
  have dp : 0<1-h^2 := by nlinarith only [mul_self_lt_mul_self hh.1 hh.2]
  apply nonneg_of_mul_nonneg_right _ dp
  have id (t u v : ℝ) : (1-h^2)*defect h t u v =
      (1-h^2)*(1+2*t*u*v-t^2-u^2-v^2)-2*h^2*(1-t)*(1-u)*(1-v) := by
    unfold defect
    field_simp
  rw [id]
  nlinarith only [hv]

theorem retained_face {a b c n : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hn : ‖n‖=1)
    {s : ℝ} (hs : 0.798 ≤ s) (A : ⟪n,a⟫=s) (B : ⟪n,b⟫=s) (C : ⟪n,c⟫=s) :
    0≤defect 0.798 ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ * faceWeight ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ :=
  mul_nonneg (supporting_defect ha hb hc hn (by norm_num) hs A B C) (faceWeight_nonneg _ _ _)

end T20.GeometryC12Weights
