import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
namespace T20.SphericalAngle
noncomputable section

def det (u v w : ℝ) := 1-u^2-v^2-w^2+2*u*v*w
def angle (u v w : ℝ) := Real.arccos ((u-v*w)/Real.sqrt ((1-v^2)*(1-w^2)))

private theorem gram (u v w : ℝ) :
    (1-v^2)*(1-w^2)-(u-v*w)^2 = det u v w := by unfold det; ring

private theorem ratio {f g : ℝ → ℝ} {a df dg D : ℝ}
    (hf : HasDerivAt f df a) (hg : HasDerivAt g dg a) (hp : 0 < g a) (hd : 0 < D)
    (hid : g a-(f a)^2 = D) :
    HasDerivAt (fun x => Real.arccos (f x/Real.sqrt (g x)))
      ((f a*dg-2*g a*df)/(2*g a*Real.sqrt D)) a := by
  have sg := Real.sqrt_pos.mpr hp
  have sd := Real.sqrt_pos.mpr hd
  have normId : 1-(f a/Real.sqrt (g a))^2 = D/g a := by
    rw [div_pow, Real.sq_sqrt hp.le]
    field_simp
    linarith only [hid]
  have pos : 0 < 1-(f a/Real.sqrt (g a))^2 := normId ▸ div_pos hd hp
  have h1 : f a/Real.sqrt (g a) ≠ -1 := by intro e; rw [e] at pos; norm_num at pos
  have h2 : f a/Real.sqrt (g a) ≠ 1 := by intro e; rw [e] at pos; norm_num at pos
  apply ((Real.hasDerivAt_arccos h1 h2).comp a (hf.fun_div (hg.sqrt hp.ne') sg.ne')).congr_deriv
  rw [normId, Real.sqrt_div hd.le]
  change -(1/(Real.sqrt D/Real.sqrt (g a))) *
    ((df*Real.sqrt (g a) - f a*(dg/(2*Real.sqrt (g a))))/(Real.sqrt (g a))^2) = _
  calc
    _ = (f a*dg-2*(Real.sqrt (g a))^2*df)/(2*(Real.sqrt (g a))^2*Real.sqrt D) := by
      field_simp [sg.ne',sd.ne']
      <;> ring
    _ = _ := by rw [Real.sq_sqrt hp.le]

theorem primary {u v w : ℝ} (hv : 0 < 1-v^2) (hw : 0 < 1-w^2) (hd : 0 < det u v w) :
    HasDerivAt (fun x => angle x v w) (-(1/Real.sqrt (det u v w))) u := by
  have h := ratio (f:=fun x => x-v*w) (g:=fun _ => (1-v^2)*(1-w^2))
    ((hasDerivAt_id' u).sub_const (v*w)) (hasDerivAt_const u _) (mul_pos hv hw) hd (gram u v w)
  apply h.congr_deriv
  try dsimp
  field_simp [(Real.sqrt_pos.mpr hd).ne',hv.ne',hw.ne']
  <;> ring

theorem secondary {u v w : ℝ} (hv : 0 < 1-v^2) (hw : 0 < 1-w^2) (hd : 0 < det u v w) :
    HasDerivAt (fun y => angle u y w)
      ((w-u*v)/((1-v^2)*Real.sqrt (det u v w))) v := by
  have hdv : HasDerivAt (fun y : ℝ => (1-y^2)*(1-w^2)) ((-2*v)*(1-w^2)) v := by
    apply ((((hasDerivAt_id' v).pow 2).const_sub 1).mul_const (1-w^2)).congr_deriv
    dsimp; ring
  have hf : HasDerivAt (fun y : ℝ => u-y*w) (-w) v := by
    simpa using (((hasDerivAt_id' v).mul_const w).const_sub u)
  apply (ratio hf hdv (mul_pos hv hw) hd (gram u v w)).congr_deriv
  try dsimp
  field_simp [(Real.sqrt_pos.mpr hd).ne',hv.ne',hw.ne']
  <;> ring

private theorem det_x (u v w : ℝ) : HasDerivAt (fun x => det x v w) (2*(v*w-u)) u := by
  have h := (((((hasDerivAt_id' u).pow 2).const_sub 1).sub_const (v^2)).sub_const (w^2)).fun_add
    ((((hasDerivAt_id' u).const_mul 2).mul_const v).mul_const w)
  exact h.congr_deriv (by dsimp; ring)

private theorem det_y (u v w : ℝ) : HasDerivAt (fun y => det u y w) (2*(u*w-v)) v := by
  have h := ((((hasDerivAt_id' v).pow 2).const_sub (1-u^2)).sub_const (w^2)).fun_add
    (((hasDerivAt_id' v).const_mul (2*u)).mul_const w)
  exact h.congr_deriv (by dsimp; ring)

theorem primary₂ {u v w : ℝ} (hd : 0 < det u v w) :
    HasDerivAt (fun x => -(1/Real.sqrt (det x v w)))
      ((v*w-u)/(Real.sqrt (det u v w))^3) u := by
  have sg := (Real.sqrt_pos.mpr hd).ne'
  apply ((HasDerivAt.fun_div (hasDerivAt_const u 1) ((det_x u v w).sqrt hd.ne') sg).fun_neg).congr_deriv
  try dsimp
  field_simp [sg]
  <;> ring

theorem secondary₂ {u v w : ℝ} (hv : 0 < 1-v^2) (hd : 0 < det u v w) :
    HasDerivAt (fun y => (w-u*y)/((1-y^2)*Real.sqrt (det u y w)))
      ((2*v*w-u*(1+v^2))/((1-v^2)^2*Real.sqrt (det u v w)) +
      (w-u*v)*(v-u*w)/((1-v^2)*(Real.sqrt (det u v w))^3)) v := by
  have sg := (Real.sqrt_pos.mpr hd).ne'
  have hf := (((hasDerivAt_id' v).const_mul u).const_sub w)
  have hg := (((hasDerivAt_id' v).pow 2).const_sub 1).fun_mul ((det_y u v w).sqrt hd.ne')
  apply (hf.fun_div hg (mul_ne_zero hv.ne' sg)).congr_deriv
  try dsimp
  field_simp [sg,hv.ne']
  <;> ring

theorem swap (u v w : ℝ) : angle u v w = angle u w v := by unfold angle; rw [mul_comm v w,mul_comm (1-v^2)]
#print axioms primary₂
#print axioms secondary₂
end
end T20.SphericalAngle
