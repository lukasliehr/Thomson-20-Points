import T20.Rank.RadialSound
import T20.Interpolation
namespace T20.Rank.Radial
open Finset
noncomputable section
def price (g : Fin 7 → ℤ) (x : ℝ) := (g 0:ℝ)*Dihedral.rad x+∑ l : Fin 6,(-2*(g l.succ:ℝ))*(p l).eval x
def rate (g : Fin 7 → ℤ) : ℤ := 3*g 0 + ∑ l : Fin 6, |g l.succ| * curve l
private def dPrice (g : Fin 7 → ℤ) (x : ℝ) := (g 0:ℝ)*Dihedral.rad x^3+∑ l : Fin 6,(-2*(g l.succ:ℝ))*(p l).derivative.eval x
private def d2Price (g : Fin 7 → ℤ) (x : ℝ) := (g 0:ℝ)*(3*Dihedral.rad x^5)+∑ l : Fin 6,(-2*(g l.succ:ℝ))*(p l).derivative.derivative.eval x

private theorem first (g : Fin 7 → ℤ) {x : ℝ} (hx : x<1) : HasDerivAt (price g) (dPrice g x) x := by
  exact ((Dihedral.rad_deriv hx).const_mul (g 0:ℝ)).add (HasDerivAt.fun_sum fun (l : Fin 6) _ => ((p l).hasDerivAt x).const_mul (-2*(g l.succ:ℝ)))
private theorem second (g : Fin 7 → ℤ) {x : ℝ} (hx : x<1) : HasDerivAt (dPrice g) (d2Price g x) x := by
  have base : HasDerivAt (fun x => Dihedral.rad x^3) (3*Dihedral.rad x^5) x := by
    apply ((Dihedral.rad_deriv hx).pow 3).congr_deriv; norm_num; ring
  exact (base.const_mul (g 0:ℝ)).add (HasDerivAt.fun_sum fun (l : Fin 6) _ => ((p l).derivative.hasDerivAt x).const_mul (-2*(g l.succ:ℝ)))

theorem segment_loss (g : Fin 7 → ℤ) (g0 : 0≤g 0) {a b s : ℝ} (ha : -1≤a) (hb : b≤1/2)
    (step : b=a+1/4096) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    2^26*GridSupport.lerp s (price g a) (price g b) - (rate g:ℝ)/2 ≤
      2^26*price g (GridSupport.lerp s a b) := by
  have gpos : (0:ℝ)≤g 0 := by exact_mod_cast g0
  have hp : 0 ≤ rate g := add_nonneg (by positivity : (0:ℤ)≤3*g 0)
    (sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (Int.natCast_nonneg _))
  have bound (x : ℝ) (hx : x ∈ Set.Icc a b) : d2Price g x ≤ (rate g:ℝ) := by
    have xl : -1≤x := ha.trans hx.1
    have xu : x≤1/2 := hx.2.trans hb
    have rad0 : 0 ≤ Dihedral.rad x := by unfold Dihedral.rad; positivity
    have arg : 1 ≤ 2-2*x := by linarith
    have r1 : Dihedral.rad x ≤ 1 := inv_le_one_of_one_le₀ ((Real.one_le_sqrt).2 arg)
    have part : 3*Dihedral.rad x^5 ≤ 3 := by linarith only [pow_le_one₀ (n:=5) rad0 r1]
    unfold d2Price rate
    push_cast
    apply add_le_add
    · simpa only [mul_comm 3 (g 0:ℝ)] using mul_le_mul_of_nonneg_left part gpos
    · apply sum_le_sum; intro l _
      have h := curvature l xl (by linarith only [xu])
      calc
        _ ≤ |(-2*(g l.succ:ℝ))*(p l).derivative.derivative.eval x| := le_abs_self _
        _ = |(g l.succ:ℝ)| * |2*(p l).derivative.derivative.eval x| := by rw [show (-2*(g l.succ:ℝ))*(p l).derivative.derivative.eval x = -((g l.succ:ℝ)*(2*(p l).derivative.derivative.eval x)) by ring,abs_neg,abs_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have seg := Interpolation.lower_error (price g) (dPrice g) (d2Price g) (show a≤b by linarith) hs (by exact_mod_cast hp)
    (fun x hx => first g (by linarith only [hx.2,hb])) (fun x hx => second g (by linarith only [hx.2,hb])) bound
  rw [show b-a=1/4096 by linarith] at seg
  linarith only [seg]
#print axioms segment_loss
end
end T20.Rank.Radial
