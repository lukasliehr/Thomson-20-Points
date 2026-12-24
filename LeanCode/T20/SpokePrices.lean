import T20.GeometryRadialEight0
import T20.GeometryRadialEight1
import T20.GeometryRadialEight2
import T20.GeometryRadialNine0
import T20.GeometryRadialNine1
import T20.GeometryRadialNine2
import T20.GeometryValCurveLink
noncomputable section
namespace T20.GeometryRadial
open T20.Separation
private theorem valence_chord {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    1-(Real.sqrt (2-2*t))^2/2=t := by rw [Real.sq_sqrt (by linarith [ht.2])]; ring
theorem Eight0_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Eight0.H (arg t)-(1570209/35184372088832) ≤ (1-(1+t)/2*(Eight0.L1 (arg t)+Eight0.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Eight0.checked h.1 h.2.1
  rw [valence_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Eight1_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Eight1.H (arg t)-(34172255/281474976710656) ≤ (1-(1+t)/2*(Eight1.L1 (arg t)+Eight1.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Eight1.checked h.1 h.2.1
  rw [valence_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Eight2_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Eight2.H (arg t)-(7440385/281474976710656) ≤ (1-(1+t)/2*(Eight2.L1 (arg t)+Eight2.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Eight2.checked h.1 h.2.1
  rw [valence_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Nine0_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Nine0.H (arg t)-(5401293/281474976710656) ≤ (1-(1+t)/2*(Nine0.L1 (arg t)+Nine0.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Nine0.checked h.1 h.2.1
  rw [valence_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Nine1_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Nine1.H (arg t)-(6468039/281474976710656) ≤ (1-(1+t)/2*(Nine1.L1 (arg t)+Nine1.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Nine1.checked h.1 h.2.1
  rw [valence_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Nine2_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Nine2.H (arg t)-(5582429/281474976710656) ≤ (1-(1+t)/2*(Nine2.L1 (arg t)+Nine2.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Nine2.checked h.1 h.2.1
  rw [valence_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
end T20.GeometryRadial
