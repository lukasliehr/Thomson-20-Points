import T20.GeometryRadialTwo0
import T20.GeometryRadialTwo1
import T20.GeometryRadialTwo2
import T20.GeometryRadialStar0
import T20.GeometryRadialStar1
import T20.GeometryRadialStar2
import T20.SepAnchors
import T20.GeometryDegreePrices
open T20.Separation
noncomputable section
namespace T20.GeometryRadial
private theorem prod_chord_pole {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) : 1-(Real.sqrt (2-2*t))^2/2=t := by rw [Real.sq_sqrt (by linarith [ht.2])]; ring
theorem Two0_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Two0.H (arg t)-(5346741/281474976710656) ≤ (1-(1+t)/2*(Two0.L1 (arg t)+Two0.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Two0.checked h.1 h.2.1
  rw [prod_chord_pole ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Two1_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Two1.H (arg t)-(10188845/281474976710656) ≤ (1-(1+t)/2*(Two1.L1 (arg t)+Two1.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Two1.checked h.1 h.2.1
  rw [prod_chord_pole ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Two2_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Two2.H (arg t)-(5814895/281474976710656) ≤ (1-(1+t)/2*(Two2.L1 (arg t)+Two2.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Two2.checked h.1 h.2.1
  rw [prod_chord_pole ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Star0_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Star0.H (arg t)-(23021171/281474976710656) ≤ (1-(1+t)/2*(Star0.L1 (arg t)+Star0.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Star0.checked h.1 h.2.1
  rw [prod_chord_pole ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Star1_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Star1.H (arg t)-(213031/4398046511104) ≤ (1-(1+t)/2*(Star1.L1 (arg t)+Star1.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Star1.checked h.1 h.2.1
  rw [prod_chord_pole ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Star2_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Star2.H (arg t)-(5350547/281474976710656) ≤ (1-(1+t)/2*(Star2.L1 (arg t)+Star2.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Star2.checked h.1 h.2.1
  rw [prod_chord_pole ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
end T20.GeometryRadial
