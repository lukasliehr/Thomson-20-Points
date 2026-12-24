import T20.V16.LedgerH1
import T20.V16.LedgerI1S0
import T20.V16.LedgerI1S1
import T20.V16.CountSumWitness
import T20.GeometryValCurveLink
namespace T20.V16.Radial1
open T20.GeometryRadial T20.Valence
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
noncomputable section
theorem rad (t : ℝ) : radial1.approx t = LedgerH1.H (LedgerH1.arg t) := by
  have coords : radial1.arg t=LedgerH1.arg t := by
    norm_num [Curve.arg,radial1,LedgerH1.arg] <;> ring
  have e : radial1.approx t = direct (radial1.arg t) 0 radial1.terms / 2^radial1.prec := by simp [Curve.approx,direct_sum,Curves.seriesR]
  rw [e,coords]
  change direct (LedgerH1.arg t) 0 ([681545758881247, 255024162811702, 75953764303728, 26024567908414, 9162232072091, 3543405361933, 1725153336829, 419729806027, 84395059983, 20752651550, 5457824520, 1448457355, 388945521, 105387749, 28755090, 7889174, 2174139, 601377, 166862, 46421, 12944, 3616, 1011, 282, 72]:List ℤ) / 2^49 = _
  norm_num [direct,LedgerH1.H] <;> ring
theorem inv (t : ℝ) : inverse1.approx t = LedgerI1S0.H (LedgerI1S0.arg t) := by
  have coords : inverse1.arg t=LedgerI1S0.arg t := by
    norm_num [Curve.arg,inverse1,LedgerI1S0.arg] <;> ring
  have e : inverse1.approx t = direct (inverse1.arg t) 0 inverse1.terms / 2^inverse1.prec := by simp [Curve.approx,direct_sum,Curves.seriesR]
  rw [e,coords]
  change direct (LedgerI1S0.arg t) 0 ([833748926719108, 698196532202526, 248653078391740, 83088145756703, 26830007946998, 8480323471680, 2641457290885, 814039579648, 248843711132, 75585703520, 22841201413, 6873180312, 2060885101, 616081173, 183693100, 54646892, 16224668, 4808650, 1422952, 420480, 124087, 36557, 10690, 2894]:List ℤ) / 2^49 = _
  norm_num [direct,LedgerI1S0.H] <;> ring
theorem force (t : ℝ) : radial1.linear t = LedgerH1.L (LedgerH1.arg t) := by
  have coords : radial1.arg t=LedgerH1.arg t := by
    norm_num [Curve.arg,radial1,LedgerH1.arg] <;> ring
  have step : radial1.linear t = direct (radial1.arg t) 0 radial1.force / 2^(radial1.prec+1) := by
    simp [Curve.linear,direct_sum,Curves.seriesR]
  rw [step,coords]
  change direct (LedgerH1.arg t) 0 ([65735669165308, 51385082206300, 23368795263004, 9753452163682, 3498364018352, 1515068611988, 1117463509518, 35847067506, -9633350486]:List ℤ) / 2^50 = _
  norm_num [direct,LedgerH1.L] <;> ring
theorem fits {t : ℝ} (h : (span true).contains t) :
    0<Real.sqrt (2-2*t) ∧ (93778068006775/140737488355328) ≤ Real.sqrt (2-2*t) ∧ Real.sqrt (2-2*t)≤(169633925336829/140737488355328) ∧
    1-(Real.sqrt (2-2*t))^2/2=t := by
  norm_num [span,V16.Span.contains] at h
  have p : 0<2-2*t := by linarith only [h.2]
  exact ⟨Real.sqrt_pos.mpr p,Real.le_sqrt_of_sq_le (by linarith only [h.2]),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h.1]⟩,by rw [Real.sq_sqrt p.le];ring⟩

theorem prices {t : ℝ} (h : (span true).contains t) :
    radial1.approx t-radial1.loss ≤ (1+(1+t)*radial1.linear t)*(Real.sqrt (2-2*t))⁻¹ ∧
    |inverse1.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ inverse1.loss := by
  obtain ⟨hp,hl,hh,eq⟩ := fits h
  have r := LedgerH1.checked hl hh
  have u := LedgerI1S0.checked hl hh
  have v := LedgerI1S1.checked hl hh
  rw [eq] at r u v
  have rv : LedgerI1S1.H (LedgerI1S1.arg t)=LedgerI1S0.H (LedgerI1S0.arg t) := rfl
  rw [rv] at v
  rw [rad,force,inv]
  have err : radial1.loss = (112590:ℝ)/2^49 := rfl
  have er : inverse1.loss = (1688850:ℝ)/2^49 := rfl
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
end T20.V16.Radial1
