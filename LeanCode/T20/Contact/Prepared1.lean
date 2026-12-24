import T20.Contact.CountH1
import T20.Contact.CountI1S0
import T20.Contact.CountI1S1
import T20.Contact.CountSumWitness
import T20.GeometryValCurveLink
namespace T20.Counts.Radial1
open T20.Curves T20.GeometryRadial T20.Valence
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
noncomputable section
theorem rad (t : ℝ) : hRadial1.approx t = CountH1.H (CountH1.arg t) := by
  have coords : hRadial1.arg t=CountH1.arg t := by
    norm_num [Curve.arg,hRadial1,CountH1.arg] <;> ring
  rw [approx_direct,coords]
  change direct (CountH1.arg t) 0 ([698857977179484, 159661632983972, 27189112927476, 6447117729829, 1665714845011, 267682884130, 57860218877, 12709817229, 2761117332, 606630163, 134209192, 29853340, 6669817, 1495623, 336413, 75870, 17151, 3885, 882, 200, 45, 10, 1, 0, -1]:List ℤ) / 2^49 = _
  norm_num [direct,CountH1.H] <;> ring
theorem inv (t : ℝ) : hInverse1.approx t = CountI1S0.H (CountI1S0.arg t) := by
  have coords : hInverse1.arg t=CountI1S0.arg t := by
    norm_num [Curve.arg,hInverse1,CountI1S0.arg] <;> ring
  rw [approx_direct,coords]
  change direct (CountI1S0.arg t) 0 ([971602493536110, 666907108758736, 193330825533628, 52489420815150, 13761105259207, 3530038177128, 892174007530, 223064440173, 55315902598, 13629286949, 3340733615, 815369540, 198295265, 48078272, 11626487, 2805173, 675466, 162360, 38964, 9337, 2233, 533, 124, 27]:List ℤ) / 2^49 = _
  norm_num [direct,CountI1S0.H] <;> ring
theorem force (t : ℝ) : hRadial1.linear t = CountH1.L (CountH1.arg t) := by
  have coords : hRadial1.arg t=CountH1.arg t := by
    norm_num [Curve.arg,hRadial1,CountH1.arg] <;> ring
  have step : hRadial1.linear t = direct (hRadial1.arg t) 0 hRadial1.force / 2^(hRadial1.prec+1) := by
    simp [Curve.linear,direct_sum,Curves.seriesR]
  rw [step,coords]
  change direct (CountH1.arg t) 0 ([46331566547408, -9980686011008, -856138145000, 1111552010778, 419332511804, -64467287180, 2638920728]:List ℤ) / 2^50 = _
  norm_num [direct,CountH1.L] <;> ring
theorem fits {t : ℝ} (h : (span true).contains t) :
    0<Real.sqrt (2-2*t) ∧ (93778068006775/140737488355328) ≤ Real.sqrt (2-2*t) ∧ Real.sqrt (2-2*t)≤(37731035569915/35184372088832) ∧
    1-(Real.sqrt (2-2*t))^2/2=t := by
  norm_num [span,Bern.Span.contains] at h
  have p : 0<2-2*t := by linarith only [h.2]
  exact ⟨Real.sqrt_pos.mpr p,Real.le_sqrt_of_sq_le (by linarith only [h.2]),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h.1]⟩,by rw [Real.sq_sqrt p.le];ring⟩

theorem prices {t : ℝ} (h : (span true).contains t) :
    hRadial1.approx t-hRadial1.loss ≤ (1+(1+t)*hRadial1.linear t)*(Real.sqrt (2-2*t))⁻¹ ∧
    |hInverse1.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ hInverse1.loss := by
  obtain ⟨hp,hl,hh,eq⟩ := fits h
  have r := CountH1.checked hl hh
  have u := CountI1S0.checked hl hh
  have v := CountI1S1.checked hl hh
  rw [eq] at r u v
  have rv : CountI1S1.H (CountI1S1.arg t)=CountI1S0.H (CountI1S0.arg t) := rfl
  rw [rv] at v
  rw [rad,force,inv]
  have err : hRadial1.loss = (112590:ℝ)/2^49 := rfl
  have er : hInverse1.loss = (1688850:ℝ)/2^49 := rfl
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
end T20.Counts.Radial1
