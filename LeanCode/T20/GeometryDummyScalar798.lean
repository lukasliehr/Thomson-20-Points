import T20.GeometryDummyData
import T20.GeometryValCurveLink
import T20.GeometryRadialCap798R
noncomputable section
namespace T20.Dummy.Scalar798
open T20.Valence Curves
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
theorem invH (t : ℝ) : cap798.data.inv.approx t = GeometryRadial.Inverse0.H (GeometryRadial.arg t) := by
  have coords : cap798.data.inv.arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show cap798.data.inv.lo=0 by rfl,show cap798.data.inv.hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([224727752076991, 306802769793664, 185302226529127, 106197179474353, 59096747145428, 32270632216464, 17391120799295, 9281639070218, 4916728592163, 2589135631362, 1356885202772, 708270991950, 368465770061, 191139035276, 98906663580, 51069523738, 26318849127, 13540038594, 6954155681, 3564481526, 1820211018, 919420329, 446123201, 180827557]:List ℤ)/(2:ℝ)^48=_
  norm_num [direct,GeometryRadial.Inverse0.H] <;> ring
theorem invErr : cap798.data.inv.loss=(441782067/281474976710656) := by change (441782067:ℝ)/2^48=_; norm_num
theorem radH (t : ℝ) : (cap798.data.rad 2).approx t = GeometryRadial.Cap798R.H (GeometryRadial.arg t) := by
  have coords : (cap798.data.rad 2).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (cap798.data.rad 2).lo=0 by rfl,show (cap798.data.rad 2).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([227964619327969, 118722863198906, 44364809205200, 18359370749813, 7847526289218, 3353093122117, 1419535216658, 622173956860, 297698085849, 147583115763, 71783088489, 34705531236, 16775429101, 8117233937, 3933381237, 1908889134, 927759311, 451536269, 220040442, 107346053, 52402182, 25557229, 12375251, 5791291, 2288040]:List ℤ)/(2:ℝ)^48=_
  norm_num [direct,GeometryRadial.Cap798R.H] <;> ring
theorem radErr : (cap798.data.rad 2).loss=(626635/35184372088832) := by change (5013080:ℝ)/2^48=_; norm_num
theorem coef (t : ℝ) : cap798.data.weight 1 1 t=GeometryRadial.Cap798R.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-2159661104800, 876226525164, 289016882899, 171413877733, 169307513352, 158930225575, 135916955315, 50658070550, 2916175167]:List ℤ)/(2:ℝ)^48=_
  norm_num [direct,GeometryRadial.Cap798R.L1] <;> ring
theorem radial (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    (cap798.data.rad 2).approx t-(cap798.data.rad 2).loss ≤
      (1-(1+t)*cap798.data.weight 1 1 t)*(Real.sqrt (2-2*t))⁻¹ := by
  have h := GeometryRadial.chord_bounds ht
  have p := GeometryRadial.Cap798R.checked h.1 h.2.1
  rw [show 1-(Real.sqrt (2-2*t))^2/2=t by rw [Real.sq_sqrt (by linarith [ht.2])]; ring] at p
  rw [radH,radErr,coef,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  change 0≤1-(1+t)/2*(GeometryRadial.Cap798R.L1 (GeometryRadial.arg t)+GeometryRadial.Cap798R.L1 (GeometryRadial.arg t))-_ at p
  linarith only [p]
theorem inverse (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    |cap798.data.inv.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ cap798.data.inv.loss := by
  rw [invH,invErr,abs_sub_comm]
  exact GeometryRadial.inverse_error ht
end T20.Dummy.Scalar798
