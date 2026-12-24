import T20.GeometryRadialInverse0
import T20.GeometryRadialInverse1
import T20.GeometryRadialLow0
import T20.GeometryRadialLow1
import T20.GeometryRadialLow2
import T20.GeometryRadialHigh0
import T20.GeometryRadialHigh1
import T20.GeometryRadialHigh2
import T20.GeometryRadialSeven0
import T20.GeometryRadialSeven1
import T20.GeometryRadialSeven2
import T20.SepAnchors
open T20.Separation
noncomputable section
namespace T20.GeometryRadial
theorem chord_bounds {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    (366320578151/549755813888) ≤ Real.sqrt (2-2*t) ∧ Real.sqrt (2-2*t)≤2 ∧ 0<Real.sqrt (2-2*t) := by
  refine ⟨Real.le_sqrt_of_sq_le (by linarith [ht.2]),Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [ht.1]⟩,
    Real.sqrt_pos.mpr (by linarith [ht.2])⟩
private theorem prod_chord {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    1-(Real.sqrt (2-2*t))^2/2=t := by rw [Real.sq_sqrt (by linarith [ht.2])]; ring
theorem inverse_error {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    |coul t^3-Inverse0.H (arg t)| ≤ (441782067/281474976710656) := by
  let r := Real.sqrt (2-2*t)
  have h := chord_bounds ht
  have hl := Inverse0.checked (r:=r) h.1 h.2.1
  have hu := Inverse1.checked (r:=r) h.1 h.2.1
  change 0≤r^3*(Inverse0.H (arg (1-r^2/2))+(441782067/281474976710656))-1 at hu
  have e : 1-r^2/2=t := prod_chord ht
  rw [e] at hl hu
  have pos : 0<r^3 := pow_pos h.2.2 3
  have h₁ : Inverse0.H (arg t)-(441782067/281474976710656) ≤ 1/r^3 :=
    (le_div_iff₀ pos).mpr (by linarith only [hl])
  have h₂ : 1/r^3≤Inverse0.H (arg t)+(441782067/281474976710656) :=
    (div_le_iff₀ pos).mpr (by linarith only [hu])
  change |r⁻¹^3-Inverse0.H (arg t)|≤(441782067/281474976710656)
  rw [inv_pow,← one_div,abs_le]
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
theorem Low0_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Low0.H (arg t)-(4856189/140737488355328) ≤ (1-(1+t)/2*(Low0.L1 (arg t)+Low0.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Low0.checked h.1 h.2.1
  rw [prod_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Low1_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Low1.H (arg t)-(4146381/140737488355328) ≤ (1-(1+t)/2*(Low1.L1 (arg t)+Low1.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Low1.checked h.1 h.2.1
  rw [prod_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Low2_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Low2.H (arg t)-(3822797/140737488355328) ≤ (1-(1+t)/2*(Low2.L1 (arg t)+Low2.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Low2.checked h.1 h.2.1
  rw [prod_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem High0_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    High0.H (arg t)-(5501503/281474976710656) ≤ (1-(1+t)/2*(High0.L1 (arg t)+High0.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := High0.checked h.1 h.2.1
  rw [prod_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem High1_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    High1.H (arg t)-(2703979/140737488355328) ≤ (1-(1+t)/2*(High1.L1 (arg t)+High1.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := High1.checked h.1 h.2.1
  rw [prod_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem High2_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    High2.H (arg t)-(1394449/70368744177664) ≤ (1-(1+t)/2*(High2.L1 (arg t)+High2.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := High2.checked h.1 h.2.1
  rw [prod_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Seven0_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Seven0.H (arg t)-(1397111/70368744177664) ≤ (1-(1+t)/2*(Seven0.L1 (arg t)+Seven0.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Seven0.checked h.1 h.2.1
  rw [prod_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Seven1_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Seven1.H (arg t)-(811661/35184372088832) ≤ (1-(1+t)/2*(Seven1.L1 (arg t)+Seven1.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Seven1.checked h.1 h.2.1
  rw [prod_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
theorem Seven2_price {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    Seven2.H (arg t)-(1403671/70368744177664) ≤ (1-(1+t)/2*(Seven2.L1 (arg t)+Seven2.L2 (arg t)))*coul t := by
  have h := chord_bounds ht
  have q := Seven2.checked h.1 h.2.1
  rw [prod_chord ht] at q
  rw [coul,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  linarith only [q]
end T20.GeometryRadial
