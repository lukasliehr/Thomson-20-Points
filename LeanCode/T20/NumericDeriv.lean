import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
namespace T20.Numeric
noncomputable def pairPotential (t : ℝ) := (Real.sqrt (2-2*t))⁻¹

theorem derivPair {g : ℝ → ℝ} {a t : ℝ} (hg : HasDerivAt g a t) (h : 0 < 2-2*g t) :
    HasDerivAt (fun u => pairPotential (g u)) ((pairPotential (g t))^3*a) t := by
  have h0 : Real.sqrt (2-2*g t) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have h1 : HasDerivAt (fun u => 2-2*g u) (-(2*a)) t := HasDerivAt.const_sub 2 (hg.const_mul 2)
  apply ((h1.sqrt h.ne').fun_inv h0).congr_deriv
  unfold pairPotential
  field_simp [h0] <;> ring

theorem derivPairPartial {g v : ℝ → ℝ} {a b t : ℝ} (hg : HasDerivAt g a t) (hv : HasDerivAt v b t)
    (h : 0 < 2-2*g t) : HasDerivAt (fun u => pairPotential (g u)^3*v u)
      (3*pairPotential (g t)^5*a*v t + pairPotential (g t)^3*b) t := by
  apply (HasDerivAt.fun_mul ((derivPair hg h).pow 3) hv).congr_deriv
  norm_num <;> ring <;> simp

noncomputable def circleRadius (t : ℝ) := Real.sqrt (1-t^2)

theorem derivRadius (x : ℝ) (h : 0 < 1-x^2) : HasDerivAt circleRadius (-x/circleRadius x) x := by
  have h0 : Real.sqrt (1-x^2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hd : HasDerivAt (fun t : ℝ => 1-t^2) (-(2*x)) x := by
    apply (HasDerivAt.const_sub 1 ((hasDerivAt_id' x).pow 2)).congr_deriv
    norm_num
  apply (hd.sqrt h.ne').congr_deriv
  unfold circleRadius
  field_simp [h0] <;> ring

theorem derivRadiusPartial (x : ℝ) (h : 0 < 1-x^2) :
    HasDerivAt (fun u => -u/circleRadius u) (-(circleRadius x)⁻¹^3) x := by
  have hr : circleRadius x ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hs : circleRadius x ^ 2 = 1-x^2 := Real.sq_sqrt h.le
  apply (HasDerivAt.fun_div (HasDerivAt.neg (hasDerivAt_id' x)) (derivRadius x h) hr).congr_deriv
  change (-1 * circleRadius x - (-x)*(-x/circleRadius x))/circleRadius x^2 = _
  field_simp [hr] <;> nlinarith [hs]

theorem affineRadialFirst (A B C : ℝ) {g : ℝ → ℝ} {t v : ℝ} (hg : HasDerivAt g v t)
    (h : 0 < 1-g t^2) : HasDerivAt (fun s => A+B*g s+C*circleRadius (g s))
      ((B+C*(-g t/circleRadius (g t)))*v) t := by
  apply (HasDerivAt.add (HasDerivAt.add (hasDerivAt_const t A) (hg.const_mul B)) (HasDerivAt.const_mul C ((derivRadius _ h).comp t hg))).congr_deriv
  ring

theorem affineRadialSecond (B C : ℝ) {g : ℝ → ℝ} {t v : ℝ} (hg : HasDerivAt g v t)
    (h : 0 < 1-g t^2) : HasDerivAt (fun s => B+C*(-g s/circleRadius (g s)))
      (C*(-(circleRadius (g t))⁻¹^3)*v) t := by
  apply (HasDerivAt.add (hasDerivAt_const t B) (HasDerivAt.const_mul C ((derivRadiusPartial _ h).comp t hg))).congr_deriv
  ring
end T20.Numeric
