import T20.Contact.CountH0
import T20.Contact.CountI0S0
import T20.Contact.CountI0S1
import T20.Contact.CountSumWitness
import T20.GeometryValCurveLink
namespace T20.Counts.Radial0
open T20.Curves T20.GeometryRadial T20.Valence
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
noncomputable section
theorem rad (t : ℝ) : hRadial0.approx t = CountH0.H (CountH0.arg t) := by
  have coords : hRadial0.arg t=CountH0.arg t := by
    norm_num [Curve.arg,hRadial0,CountH0.arg] <;> ring
  rw [approx_direct,coords]
  change direct (CountH0.arg t) 0 ([391756290121925, 132784145577630, 27597057969697, 6219836815217, 1277073027353, 134477019355, -24813606291, -6960561963, 1397245630, 724951425, 260339231, 84939492, 26624698, 8177779, 2483139, 748785, 224811, 67306, 20114, 6003, 1790, 534, 158, 47, 12]:List ℤ) / 2^49 = _
  norm_num [direct,CountH0.H] <;> ring
theorem inv (t : ℝ) : hInverse0.approx t = CountI0S0.H (CountI0S0.arg t) := by
  have coords : hInverse0.arg t=CountI0S0.arg t := by
    norm_num [Curve.arg,hInverse0,CountI0S0.arg] <;> ring
  rw [approx_direct,coords]
  change direct (CountI0S0.arg t) 0 ([192308970429674, 168320614269777, 62779389336841, 21981530682282, 7439282729477, 2464693479119, 804753012869, 259986570631, 83316388254, 26530793854, 8405093016, 2651544766, 833520416, 261230851, 81659310, 25468684, 7927688, 2463343, 764230, 236762, 73252, 22622, 6927, 1951]:List ℤ) / 2^49 = _
  norm_num [direct,CountI0S0.H] <;> ring
theorem force (t : ℝ) : hRadial0.linear t = CountH0.L (CountH0.arg t) := by
  have coords : hRadial0.arg t=CountH0.arg t := by
    norm_num [Curve.arg,hRadial0,CountH0.arg] <;> ring
  have step : hRadial0.linear t = direct (hRadial0.arg t) 0 hRadial0.force / 2^(hRadial0.prec+1) := by
    simp [Curve.linear,direct_sum,Curves.seriesR]
  rw [step,coords]
  change direct (CountH0.arg t) 0 ([63402527923656, -4810454682846, -3379643599550, -1188310196100, -953831544000, -576519497524, -137405916534]:List ℤ) / 2^50 = _
  norm_num [direct,CountH0.L] <;> ring
theorem fits {t : ℝ} (h : (span false).contains t) :
    0<Real.sqrt (2-2*t) ∧ (301848284559319/281474976710656) ≤ Real.sqrt (2-2*t) ∧ Real.sqrt (2-2*t)≤(2/1) ∧
    1-(Real.sqrt (2-2*t))^2/2=t := by
  norm_num [span,Bern.Span.contains] at h
  have p : 0<2-2*t := by linarith only [h.2]
  exact ⟨Real.sqrt_pos.mpr p,Real.le_sqrt_of_sq_le (by linarith only [h.2]),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h.1]⟩,by rw [Real.sq_sqrt p.le];ring⟩

theorem prices {t : ℝ} (h : (span false).contains t) :
    hRadial0.approx t-hRadial0.loss ≤ (1+(1+t)*hRadial0.linear t)*(Real.sqrt (2-2*t))⁻¹ ∧
    |hInverse0.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ hInverse0.loss := by
  obtain ⟨hp,hl,hh,eq⟩ := fits h
  have r := CountH0.checked hl hh
  have u := CountI0S0.checked hl hh
  have v := CountI0S1.checked hl hh
  rw [eq] at r u v
  have rv : CountI0S1.H (CountI0S1.arg t)=CountI0S0.H (CountI0S0.arg t) := rfl
  rw [rv] at v
  rw [rad,force,inv]
  have err : hRadial0.loss = (112590:ℝ)/2^49 := rfl
  have er : hInverse0.loss = (1688850:ℝ)/2^49 := rfl
  rw [err,er]
  constructor
  · rw [←div_eq_mul_inv,le_div_iff₀ hp]
    linarith only [r]
  · rw [abs_le,inv_pow,←one_div]
    have pp := pow_pos hp 3
    constructor
    · rw [le_sub_comm,div_le_iff₀ pp]
      linarith only [v]
    · rw [sub_le_comm,le_div_iff₀ pp]
      linarith only [u]
#print axioms prices
end
end T20.Counts.Radial0
