import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace T20.GeometrySupportAngle

def cosineFloor (h p : ℝ) := if p≤h^2 then Real.sqrt ((h^2-p^2)/(1-p^2))
  else Real.sqrt (h^2*(1-p)/((1-h^2)*(1+p)))

theorem height_angle {h r p s : ℝ} (hh : h∈Set.Ioo (0:ℝ) 1) (hp : p∈Set.Ico (0:ℝ) 1)
    (hr : |r|<1) (hs : h≤s) (hrs : r≤s) :
    cosineFloor h p ≤ (s-r*p)/Real.sqrt ((1-r^2)*(1-p^2)) := by
  have dh : 0<1-h^2 := by nlinarith only [mul_self_lt_mul_self hh.1.le hh.2]
  have dp : 0<1-p^2 := by nlinarith only [mul_self_lt_mul_self hp.1 hp.2]
  have dr : 0<1-r^2 := by nlinarith only [mul_self_lt_mul_self (abs_nonneg r) hr,sq_abs r]
  have den := mul_pos dr dp
  have pp : 0<1+p := by linarith [hp.1]
  have nonneg : 0≤s-r*p := by
    by_cases rh : r≤h
    · linarith only [hs,mul_le_mul_of_nonneg_right rh hp.1,mul_nonneg hh.1.le (sub_nonneg.mpr hp.2.le)]
    · linarith only [hrs,mul_nonneg (hh.1.le.trans (le_of_not_ge rh)) (sub_nonneg.mpr hp.2.le)]
  apply le_of_sq_le_sq _ (div_nonneg nonneg (Real.sqrt_nonneg _))
  rw [div_pow,Real.sq_sqrt den.le]
  apply (le_div_iff₀ den).mpr
  by_cases hph : p≤h^2
  · have ph : p≤h := by nlinarith only [hph,mul_nonneg hh.1.le (sub_nonneg.mpr hh.2.le)]
    have num : 0≤h^2-p^2 := by nlinarith only [mul_self_le_mul_self hp.1 ph]
    rw [cosineFloor,if_pos hph,Real.sq_sqrt (div_nonneg num dp.le)]
    have e : (h^2-p^2)/(1-p^2)*((1-r^2)*(1-p^2)) = (h^2-p^2)*(1-r^2) := by field_simp
    rw [e]
    have h0 : 0≤h-r*p := by
      linarith only [ph,mul_le_mul_of_nonneg_right (abs_lt.mp hr).2.le hp.1]
    nlinarith only [sq_nonneg (h*r-p),mul_self_le_mul_self h0 (show h-r*p≤s-r*p by linarith)]
  · rw [cosineFloor,if_neg hph,Real.sq_sqrt (div_nonneg (mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hp.2.le)) (mul_nonneg dh.le pp.le))]
    have e : h^2*(1-p)/((1-h^2)*(1+p))*((1-r^2)*(1-p^2)) =
        (h^2*(1-p)^2*(1-r^2))/(1-h^2) := by field_simp; ring
    rw [e]
    apply (div_le_iff₀ dh).mpr
    by_cases rh : r≤h
    · have h0 : 0≤h-r*p := by linarith only [mul_le_mul_of_nonneg_right rh hp.1,mul_nonneg hh.1.le (sub_nonneg.mpr hp.2.le)]
      have A : 0≤p^2+h^2-2*h^2*p := by nlinarith only [sq_nonneg (p-h^2),mul_nonneg (sq_nonneg h) dh.le]
      nlinarith only [mul_nonneg A (sq_nonneg (h-r)),
        mul_nonneg (mul_nonneg (mul_nonneg hh.1.le (sub_nonneg.mpr (le_of_not_ge hph))) (sub_nonneg.mpr hp.2.le)) (sub_nonneg.mpr rh),
        mul_le_mul_of_nonneg_right (mul_self_le_mul_self h0 (show h-r*p≤s-r*p by linarith)) dh.le]
    · have rr := hh.1.le.trans (le_of_not_ge rh)
      have hrp := mul_nonneg rr (sub_nonneg.mpr hp.2.le)
      nlinarith only [mul_le_mul_of_nonneg_right (mul_self_le_mul_self hrp (show r*(1-p)≤s-r*p by linarith)) dh.le,
        mul_le_mul_of_nonneg_right (mul_self_le_mul_self hh.1.le (le_of_not_ge rh)) (sq_nonneg (1-p))]
#print axioms height_angle
end T20.GeometrySupportAngle
