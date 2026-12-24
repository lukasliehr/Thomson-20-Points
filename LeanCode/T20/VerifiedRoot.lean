import T20.CandidateRoot
import T20.GradientPath
import T20.Assembly

namespace T20.Numeric
open scoped BigOperators
open Finset

noncomputable def gradientMap (x : Par) : Par →L[ℝ] ℝ :=
  ∑ k : Fin 3, (grad (represented x) k.val).real • ContinuousLinearMap.proj (R := ℝ) k

theorem gradientMap_apply (x d : Par) : gradientMap x d = ∑ k : Fin 3, (grad (represented x) k.val).real*d k := by
  simp only [gradientMap, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

private theorem derivative_at (x : Par) (hx : CandidateBox x) :
    HasFDerivAt (fun q => energy (conf q)) (gradientMap x) x := by
  have eqn : fderiv ℝ (fun q => energy (conf q)) x = gradientMap x := by
    ext1 d
    rw [gradientMap_apply, ←directional_gradient]
    apply energy_fderiv_on_direction x d hx
    simpa only [zero_smul,add_zero] using pathFirst x d 0 (by simpa only [zero_smul,add_zero] using hx)
  rw [← eqn]
  exact (energy_conf_differentiable x hx).hasFDerivAt

private theorem derivative_along (x d : Par) (t : ℝ) (hx : CandidateBox (x+t • d)) :
    HasDerivAt (fun u : ℝ => gradientMap (x+u • d) d)
      (CandidateRoot.quad (realHessian (represented (x+t • d))) d) t := by
  have h := pathSecondWith x d t hx (fun u => represented (x+u • d)) (fun u i => represented_real _ i)
  simpa only [gradientMap_apply, directional_gradient, directional_hessian, CandidateRoot.quad] using h

private theorem seed_box : CandidateBox seed := by
  constructor
  · exact ⟨by norm_num [seed,seedNum,seedDen,Matrix.cons_val,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons], by norm_num [seed,seedNum,seedDen,Matrix.cons_val,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]⟩
  constructor
  · exact ⟨by norm_num [seed,seedNum,seedDen,Matrix.cons_val,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons], by norm_num [seed,seedNum,seedDen,Matrix.cons_val,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]⟩
  · exact ⟨by norm_num [seed,seedNum,seedDen,Matrix.cons_val,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons], by norm_num [seed,seedNum,seedDen,Matrix.cons_val,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]⟩

private theorem seed_map (d : Par) : gradientMap seed d = ∑ k : Fin 3, (grad seedValue k.val).real * d k := by
  classical
  let P : ℝ → Fin 3 → Value := fun t => if t=0 then seedValue else represented (seed+t • d)
  have hreal (s : ℝ) (k : Fin 3) : (P s k).real = (seed+s • d) k := by
    by_cases h : s=0
    · subst s
      simp only [P,if_pos rfl,zero_smul,add_zero]
      rfl
    · simp only [P,if_neg h,represented_real]
  have ray := pathFirstWith seed d 0 (by simpa only [zero_smul,add_zero] using seed_box) P hreal
  simp only [P,if_pos rfl,directional_gradient] at ray
  have h := energy_fderiv_on_direction seed d seed_box ray
  rw [← (derivative_at seed seed_box).fderiv]
  exact h

private theorem seed_small : CandidateRoot.squares (fun k : Fin 3 => (grad seedValue k.val).real) ≤ CandidateRoot.ε ^ 2 := by
  let b : ℝ := 1/(2*10^104)
  have hs (k : Fin 3) : (grad seedValue k.val).real^2 ≤ b^2 := by
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp (gradientChecks k)
    have l := Value.lt_of_test ((Value.nat 0).sub (Value.rat 1 (2*10^104))) (grad seedValue k.val) hl
    have r := Value.lt_of_test (grad seedValue k.val) (Value.rat 1 (2*10^104)) hr
    have e : (Value.rat 1 (2*10^104)).real = b := by norm_num [Value.rat,b]
    have z : (Value.nat 0).real = 0 := Nat.cast_zero
    change (Value.nat 0).real - (Value.rat 1 (2*10^104)).real < _ at l
    rw [z,zero_sub,e] at l
    rw [e] at r
    exact sq_le_sq' l.le r.le
  calc
    _ ≤ ∑ _ : Fin 3, b^2 := sum_le_sum fun k _ => hs k
    _ ≤ _ := by norm_num [b,CandidateRoot.ε]

/-- Existence, uniqueness, stationarity in the parameter family, and seed localization. -/
theorem verified_critical_root : CriticalRoot :=
  CandidateRoot.criticalRoot gradientMap (fun x => realHessian (represented x)) _
    derivative_at derivative_along (fun x hx v => hessianLowerOfBalls _ (represented_ball hx) v)
    seed_map seed_small
#print axioms verified_critical_root
end T20.Numeric
