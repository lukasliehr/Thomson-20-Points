import T20.GeometryDummyData
import T20.GeometryValCurveLink
import T20.GeometryRadialCap805R
import T20.GeometryRadialCap805Inv0
import T20.GeometryRadialCap805Inv1
noncomputable section
namespace T20.Dummy.Scalar805
open T20.Valence Curves
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
theorem invH (t : ℝ) : cap805.data.inv.approx t = GeometryRadial.Cap805Inv0.H (GeometryRadial.arg t) := by
  have coords : cap805.data.inv.arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show cap805.data.inv.lo=0 by rfl,show cap805.data.inv.hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([224727752077002, 306802769793690, 185302226529171, 106197179474436, 59096747145589, 32270632216782, 17391120799922, 9281639071457, 4916728594611, 2589135636197, 1356885212318, 708271010789, 368465807229, 191139108579, 98906808095, 51069808532, 26319410124, 13541143169, 6956329487, 3568757387, 1828617008, 935936141, 478552571, 244460817, 124771141, 63629663, 32420450, 16497289, 8368980, 4202637, 2029328, 819797]:List ℤ)/(2:ℝ)^48=_
  norm_num [direct,GeometryRadial.Cap805Inv0.H] <;> ring
theorem invErr : cap805.data.inv.loss=(1001307/140737488355328) := by change (2002614:ℝ)/2^48=_; norm_num
theorem radH (t : ℝ) : (cap805.data.rad 2).approx t = GeometryRadial.Cap805R.H (GeometryRadial.arg t) := by
  have coords : (cap805.data.rad 2).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (cap805.data.rad 2).lo=0 by rfl,show (cap805.data.rad 2).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([228979093485008, 119888935063442, 44715910827947, 18644032028184, 7904507509545, 3300407531348, 1391296011829, 630521202865, 339676157425, 220390660651, 142654319680, 71270637201, 28821357038, 13047240785, 6080652730, 2874188250, 1370259639, 657110199, 316485570, 152943446, 74111617, 35993063, 17513742, 8535951, 4166265, 2036052, 996113, 487775, 238957, 116930, 56791, 26645, 10546]:List ℤ)/(2:ℝ)^48=_
  norm_num [direct,GeometryRadial.Cap805R.H] <;> ring
theorem radErr : (cap805.data.rad 2).loss=(25651/140737488355328) := by change (51302:ℝ)/2^48=_; norm_num
theorem coef (t : ℝ) : cap805.data.weight 1 1 t=GeometryRadial.Cap805R.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-3655418968894, 1515129657930, 148092789461, -42854436774, 276689164583, 215775182517, 152237378658, 43261440275, -5886168821, -44427644895, -48605340218]:List ℤ)/(2:ℝ)^48=_
  norm_num [direct,GeometryRadial.Cap805R.L1] <;> ring
theorem radial (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    (cap805.data.rad 2).approx t-(cap805.data.rad 2).loss ≤
      (1-(1+t)*cap805.data.weight 1 1 t)*(Real.sqrt (2-2*t))⁻¹ := by
  have h := GeometryRadial.chord_bounds ht
  have p := GeometryRadial.Cap805R.checked h.1 h.2.1
  rw [show 1-(Real.sqrt (2-2*t))^2/2=t by rw [Real.sq_sqrt (by linarith [ht.2])]; ring] at p
  rw [radH,radErr,coef,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  change 0≤1-(1+t)/2*(GeometryRadial.Cap805R.L1 (GeometryRadial.arg t)+GeometryRadial.Cap805R.L1 (GeometryRadial.arg t))-_ at p
  linarith only [p]
theorem inverse (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    |cap805.data.inv.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ cap805.data.inv.loss := by
  rw [invH,invErr,abs_sub_comm]
  let r := Real.sqrt (2-2*t)
  have h := GeometryRadial.chord_bounds ht
  have hl := GeometryRadial.Cap805Inv0.checked (r:=r) h.1 h.2.1
  have hu := GeometryRadial.Cap805Inv1.checked (r:=r) h.1 h.2.1
  change 0≤r^3*(GeometryRadial.Cap805Inv0.H (GeometryRadial.arg (1-r^2/2))+(1001307/140737488355328))-1 at hu
  have e : 1-r^2/2=t := (by dsimp [r]; rw [Real.sq_sqrt (by linarith [ht.2])]; ring)
  rw [e] at hl hu
  have pos : 0<r^3 := pow_pos h.2.2 3
  have h₁ : GeometryRadial.Cap805Inv0.H (GeometryRadial.arg t)-(1001307/140737488355328) ≤ 1/r^3 :=
    (le_div_iff₀ pos).mpr (by linarith only [hl])
  have h₂ : 1/r^3≤GeometryRadial.Cap805Inv0.H (GeometryRadial.arg t)+(1001307/140737488355328) :=
    (div_le_iff₀ pos).mpr (by linarith only [hu])
  change |r⁻¹^3-GeometryRadial.Cap805Inv0.H (GeometryRadial.arg t)|≤(1001307/140737488355328)
  rw [inv_pow,← one_div,abs_le]
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
end T20.Dummy.Scalar805
