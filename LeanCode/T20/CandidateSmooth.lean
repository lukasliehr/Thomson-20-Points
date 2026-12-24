import T20.CandidateSeparation
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace T20
noncomputable section
private abbrev Par := Fin 3 → ℝ
private def zcoord (k : Fin 3) (e : Bool) (q : Par) : ℝ := if e then -(q k) else q k
private def radiusOf (z : Par → ℝ) (q : Par) := Real.sqrt (1-(z q)^2)

private theorem turn_diff (p : Par) (j : Fin 3) {X Y Z : Par → ℝ}
    (hx : DifferentiableAt ℝ X p) (hy : DifferentiableAt ℝ Y p) (hz : DifferentiableAt ℝ Z p) :
    DifferentiableAt ℝ (fun q => turn j (X q) (Y q) (Z q)) p := by
  apply (differentiableAt_piLp 2).mpr
  intro k
  let c : ℝ := if j = 0 then 1 else -1/2
  let s : ℝ := if j = 0 then 0 else if j = 1 then Real.sqrt 3/2 else -Real.sqrt 3/2
  fin_cases k
  · change DifferentiableAt ℝ (fun q => c*X q-s*Y q) p
    exact (hx.const_mul c).sub (hy.const_mul s)
  · change DifferentiableAt ℝ (fun q => s*X q+c*Y q) p
    exact (hx.const_mul s).add (hy.const_mul c)
  · exact hz

theorem conf_row_differentiable (p : Par) (h : CandidateBox p) (i : Fin 20) :
    DifferentiableAt ℝ (fun q => conf q i) p := by
  have bounds (k : Fin 3) : -1 < p k ∧ p k < 1 := by
    have ha := h.1
    have hb := h.2.1
    have hc := h.2.2
    change _ ≤ _ ∧ _ ≤ _ at ha hb hc
    fin_cases k
    · change -1 < p 0 ∧ p 0 < 1; constructor <;> linarith [ha.1,ha.2]
    · change -1 < p 1 ∧ p 1 < 1; constructor <;> linarith [hb.1,hb.2]
    · change -1 < p 2 ∧ p 2 < 1; constructor <;> linarith [hc.1,hc.2]
  have dz (k : Fin 3) (e : Bool) : DifferentiableAt ℝ (zcoord k e) p := by
    cases e
    · exact differentiableAt_apply k p
    · exact (differentiableAt_apply (𝕜:=ℝ) k p).neg
  have dr (k : Fin 3) (e : Bool) : DifferentiableAt ℝ (radiusOf (zcoord k e)) p := by
    have h0 : 0 < 1-(p k)^2 := by nlinarith [mul_pos (show 0 < 1-p k by linarith [(bounds k).2]) (show 0 < 1+p k by linarith [(bounds k).1])]
    have hn : 1 - (zcoord k e p)^2 ≠ 0 := by cases e <;> simpa [zcoord] using h0.ne'
    exact ((differentiableAt_const (1:ℝ)).sub ((dz k e).pow 2)).sqrt hn
  have lower (j : Fin 3) (e : Bool) : DifferentiableAt ℝ (fun q => turn j (radiusOf (zcoord 1 e) q) 0 (zcoord 1 e q)) p :=
    turn_diff p j (dr 1 e) (differentiableAt_const 0) (dz 1 e)
  have upper (j : Fin 3) (e : Bool) : DifferentiableAt ℝ (fun q => turn j (radiusOf (zcoord 0 e) q/2) (Real.sqrt 3*radiusOf (zcoord 0 e) q/2) (zcoord 0 e q)) p :=
    turn_diff p j (by simpa only [div_eq_mul_inv] using (dr 0 e).mul_const ((2:ℝ)⁻¹))
      (by simpa only [div_eq_mul_inv] using ((dr 0 e).const_mul (Real.sqrt 3)).mul_const ((2:ℝ)⁻¹)) (dz 0 e)
  have equ (j : Fin 3) (s : ℝ) : DifferentiableAt ℝ (fun q => turn j (q 2) (s*radiusOf (zcoord 2 false) q) 0) p :=
    turn_diff p j (differentiableAt_apply 2 p) ((dr 2 false).const_mul s) (differentiableAt_const 0)
  fin_cases i
  · exact lower 0 true
  · exact equ 2 (-1)
  · exact upper 0 false
  · exact lower 2 false
  · exact differentiableAt_const _
  · exact upper 2 true
  · exact equ 0 (-1)
  · exact upper 2 false
  · exact lower 2 true
  · exact lower 0 false
  · exact upper 1 false
  · exact lower 1 false
  · exact equ 2 1
  · exact differentiableAt_const _
  · exact upper 1 true
  · exact equ 0 1
  · exact equ 1 1
  · exact equ 1 (-1)
  · exact lower 1 true
  · exact upper 0 true

theorem energy_conf_differentiable (p : Par) (h : CandidateBox p) :
    DifferentiableAt ℝ (fun q => energy (conf q)) p := by
  classical
  unfold energy
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro j _
  by_cases hij : i < j
  · simp only [if_pos hij]
    have hn : conf p i-conf p j ≠ 0 := sub_ne_zero.mpr ((conf_injective p h).ne hij.ne)
    exact (((conf_row_differentiable p h i).sub (conf_row_differentiable p h j)).norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)
  · simp only [if_neg hij]
    exact differentiableAt_const _

theorem energy_fderiv_on_direction (p d : Par) (h : CandidateBox p) {w : ℝ}
    (hw : HasDerivAt (fun t : ℝ => energy (conf (p+t • d))) w 0) :
    fderiv ℝ (fun q => energy (conf q)) p d = w := by
  have path : HasDerivAt (fun t : ℝ => p+t • d) d 0 :=
    (HasDerivAt.fun_add (hasDerivAt_const (0:ℝ) p) ((hasDerivAt_id' (0:ℝ)).smul_const d)).congr_deriv (by simp)
  have hf : HasFDerivAt (fun q => energy (conf q)) (fderiv ℝ (fun q => energy (conf q)) p) (p+(0:ℝ) • d) := by
    simpa using (energy_conf_differentiable p h).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ => energy (conf (p+t • d))) (fderiv ℝ (fun q => energy (conf q)) p d) 0 := HasFDerivAt.comp_hasDerivAt (l := fun q => energy (conf q)) (l' := fderiv ℝ (fun q => energy (conf q)) p) (f := fun t : ℝ => p+t • d) (f' := d) 0 hf path
  exact hg.unique hw
#print axioms energy_fderiv_on_direction
end
end T20
