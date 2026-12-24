import T20.V16.LedgerH0
import T20.V16.LedgerI0S0
import T20.V16.LedgerI0S1
import T20.V16.CountSumWitness
import T20.GeometryValCurveLink
namespace T20.V16.Radial0
open T20.GeometryRadial T20.Valence
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
noncomputable section
theorem rad (t : ℝ) : radial0.approx t = LedgerH0.H (LedgerH0.arg t) := by
  have coords : radial0.arg t=LedgerH0.arg t := by
    norm_num [Curve.arg,radial0,LedgerH0.arg] <;> ring
  have e : radial0.approx t = direct (radial0.arg t) 0 radial0.terms / 2^radial0.prec := by simp [Curve.approx,direct_sum,Curves.seriesR]
  rw [e,coords]
  change direct (LedgerH0.arg t) 0 ([389607514603812, 132875749249846, 31394502897737, 8376639098817, 2354429863394, 717989075373, 66857827984, -48488396839, -53046614581, -30887152122, -5272754558, -1247444487, -323330772, -87713581, -24468237, -6956496, -2005324, -584189, -171603, -50747, -15090, -4508, -1352, -404, -112]:List ℤ) / 2^49 = _
  norm_num [direct,LedgerH0.H] <;> ring
theorem inv (t : ℝ) : inverse0.approx t = LedgerI0S0.H (LedgerI0S0.arg t) := by
  have coords : inverse0.arg t=LedgerI0S0.arg t := by
    norm_num [Curve.arg,inverse0,LedgerI0S0.arg] <;> ring
  have e : inverse0.approx t = direct (inverse0.arg t) 0 inverse0.terms / 2^inverse0.prec := by simp [Curve.approx,direct_sum,Curves.seriesR]
  rw [e,coords]
  change direct (LedgerI0S0.arg t) 0 ([201394057511427, 182836200320160, 70860754078676, 25794180002904, 9077316425755, 3127495112296, 1062012357515, 356835035798, 118934440824, 39390893483, 12979625806, 4258895160, 1392502124, 453929420, 147589650, 47878964, 15501518, 5010063, 1616716, 520969, 167650, 53841, 17126, 4983]:List ℤ) / 2^49 = _
  norm_num [direct,LedgerI0S0.H] <;> ring
theorem force (t : ℝ) : radial0.linear t = LedgerH0.L (LedgerH0.arg t) := by
  have coords : radial0.arg t=LedgerH0.arg t := by
    norm_num [Curve.arg,radial0,LedgerH0.arg] <;> ring
  have step : radial0.linear t = direct (radial0.arg t) 0 radial0.force / 2^(radial0.prec+1) := by
    simp [Curve.linear,direct_sum,Curves.seriesR]
  rw [step,coords]
  change direct (LedgerH0.arg t) 0 ([36163951570988, -1990428916294, 4562749381304, -1999346530654, 1385370931922, -114890627944, -423461658150, -10417355718, -195030498170]:List ℤ) / 2^50 = _
  norm_num [direct,LedgerH0.L] <;> ring
theorem fits {t : ℝ} (h : (span false).contains t) :
    0<Real.sqrt (2-2*t) ∧ (146934251572385/140737488355328) ≤ Real.sqrt (2-2*t) ∧ Real.sqrt (2-2*t)≤(2/1) ∧
    1-(Real.sqrt (2-2*t))^2/2=t := by
  norm_num [span,V16.Span.contains] at h
  have p : 0<2-2*t := by linarith only [h.2]
  exact ⟨Real.sqrt_pos.mpr p,Real.le_sqrt_of_sq_le (by linarith only [h.2]),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h.1]⟩,by rw [Real.sq_sqrt p.le];ring⟩

theorem prices {t : ℝ} (h : (span false).contains t) :
    radial0.approx t-radial0.loss ≤ (1+(1+t)*radial0.linear t)*(Real.sqrt (2-2*t))⁻¹ ∧
    |inverse0.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ inverse0.loss := by
  obtain ⟨hp,hl,hh,eq⟩ := fits h
  have r := LedgerH0.checked hl hh
  have u := LedgerI0S0.checked hl hh
  have v := LedgerI0S1.checked hl hh
  rw [eq] at r u v
  have rv : LedgerI0S1.H (LedgerI0S1.arg t)=LedgerI0S0.H (LedgerI0S0.arg t) := rfl
  rw [rv] at v
  rw [rad,force,inv]
  have err : radial0.loss = (112590:ℝ)/2^49 := rfl
  have er : inverse0.loss = (1688850:ℝ)/2^49 := rfl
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
end T20.V16.Radial0
