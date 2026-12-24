import T20.GeometryC12Face
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

open scoped RealInnerProductSpace
noncomputable section
namespace T20.GeometryC12Weights

def vol (a b c : V) := a 0*(b 1*c 2-b 2*c 1) + a 1*(b 2*c 0-b 0*c 2) + a 2*(b 0*c 1-b 1*c 0)

theorem vol_sq {a b c : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    (vol a b c)^2 = 1+2*⟪a,b⟫*⟪a,c⟫*⟪b,c⟫-⟪a,b⟫^2-⟪a,c⟫^2-⟪b,c⟫^2 := by
  have he : (vol a b c)^2 = ⟪a,a⟫*⟪b,b⟫*⟪c,c⟫ + 2*⟪a,b⟫*⟪a,c⟫*⟪b,c⟫ -
      ⟪a,a⟫*⟪b,c⟫^2-⟪b,b⟫*⟪a,c⟫^2-⟪c,c⟫*⟪a,b⟫^2 := by
    simp only [Packed.inner_xyz,vol]
    ring
  simp only [real_inner_self_eq_norm_sq,ha,hb,hc] at he
  linarith only [he]

theorem vol_relation (a b c d v : V) :
    vol a b c * ⟪v,d⟫ - vol a b d * ⟪v,c⟫ =
      vol b c d * ⟪v,a⟫ - vol a c d * ⟪v,b⟫ := by
  simp only [vol,Packed.inner_xyz]
  ring

theorem support_sum {a b c d n : V} (ha : ‖a‖=1) (hb : ‖b‖=1)
    (A : ⟪n,a⟫=1) (B : ⟪n,b⟫=1) (C : ⟪n,c⟫=1) (D : ⟪n,d⟫≤1)
    (ht : -1<⟪a,b⟫) (hc : 0<vol a b c) (hd : vol a b d<0) :
    0 ≤ (1+⟪a,b⟫-⟪a,c⟫-⟪b,c⟫)/(vol a b c) +
      (1+⟪a,b⟫-⟪a,d⟫-⟪b,d⟫)/(-vol a b d) := by
  have h := vol_relation a b c d ((1+⟪a,b⟫) • n-a-b)
  simp only [inner_sub_left,real_inner_smul_left,A,B,C,real_inner_self_eq_norm_sq,ha,hb,
    real_inner_comm a b] at h
  rw [div_add_div _ _ hc.ne' (neg_pos.mpr hd).ne']
  apply div_nonneg _ (mul_nonneg hc.le (neg_pos.mpr hd).le)
  nlinarith only [h, mul_nonneg hc.le (mul_nonneg (show 0≤1+⟪a,b⟫ by linarith) (sub_nonneg.mpr D))]

def tilt (x : ℝ) := x/Real.sqrt (1+x^2)
theorem tilt_odd (x : ℝ) : tilt (-x) = -tilt x := by simp [tilt,neg_div]
theorem tilt_mono : Monotone tilt := by
  have deriv (x : ℝ) : HasDerivAt tilt (1/(Real.sqrt (1+x^2))^3) x := by
    have h0 : 0<1+x^2 := by positivity
    have norm := ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id' x).pow 2)).sqrt h0.ne'
    apply ((hasDerivAt_id' x).div norm (Real.sqrt_pos.mpr h0).ne').congr_deriv
    simp only [id_eq,Pi.pow_apply,Pi.add_apply,Nat.cast_ofNat,one_mul,mul_one,zero_add,pow_one]
    field_simp
    norm_num at ⊢
    nlinarith only [Real.sq_sqrt h0.le]
  exact monotone_of_deriv_nonneg (fun x => (deriv x).differentiableAt)
    (fun x => by rw [(deriv x).deriv]; positivity)

def chi (t x y : ℝ) := (1+t-x-y) / (Real.sqrt (2-2*x)*Real.sqrt (2-2*y))

private theorem ratio {A B C v k : ℝ} (hA : 0<A) (hC : 0<C) (hv : 0<v) (e : A*B=v*C) :
    k/A=B*((k/v)/C) := by
  field_simp
  linear_combination -k*e

theorem chi_formula {t x y v : ℝ} (ht : -1<t) (hx : x<1) (hy : y<1) (hv : 0<v)
    (hdet : v^2=1+2*t*x*y-t^2-x^2-y^2) :
    chi t x y = Real.sqrt ((1+t)/2)*tilt ((1+t-x-y)/v) := by
  let k := 1+t-x-y
  have d1 := Real.sqrt_pos.mpr (show 0<2-2*x by linarith)
  have d2 := Real.sqrt_pos.mpr (show 0<2-2*y by linarith)
  have d3 := Real.sqrt_pos.mpr (show 0<(1+t)/2 by linarith)
  have e : (Real.sqrt (2-2*x)*Real.sqrt (2-2*y))^2 * (1+t)/2 = v^2+k^2 := by
    rw [mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]
    unfold k
    nlinarith only [hdet]
  have n : 0<1+(k/v)^2 := by positivity
  have mult : Real.sqrt (2-2*x)*Real.sqrt (2-2*y)*Real.sqrt ((1+t)/2) =
      v*Real.sqrt (1+(k/v)^2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = (Real.sqrt (2-2*x)*Real.sqrt (2-2*y))^2*((1+t)/2) := by
        rw [mul_pow,Real.sq_sqrt (by linarith : 0≤(1+t)/2)]
      _ = v^2+k^2 := by linarith only [e]
      _ = _ := by rw [mul_pow,Real.sq_sqrt n.le]; field_simp
  exact ratio (mul_pos d1 d2) (Real.sqrt_pos.mpr n) hv mult


def edgeF (x : ℝ) := x-x^3+(3/5)*x^5-(1/7)*x^7
theorem edgeF_odd (x : ℝ) : edgeF (-x) = -edgeF x := by unfold edgeF; ring
theorem edgeF_mono : MonotoneOn edgeF (Set.Icc (-1) 1) := by
  have hd (x : ℝ) : HasDerivAt edgeF ((1-x^2)^3) x := by
    unfold edgeF
    have deriv := ((((hasDerivAt_id' x).sub ((hasDerivAt_id' x).pow 3)).add
      (((hasDerivAt_id' x).pow 5).const_mul (3/5))).sub (((hasDerivAt_id' x).pow 7).const_mul (1/7))) 
    exact deriv.congr_deriv (by norm_num <;> ring)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(hd x).deriv]
  have h := interior_subset hx
  exact pow_nonneg (by nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (show 0≤1+x by linarith [h.1])]) _

end T20.GeometryC12Weights
