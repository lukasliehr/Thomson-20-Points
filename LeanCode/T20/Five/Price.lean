import T20.Five.Data
import T20.GeometryValCurveLink
import T20.Five.CapFiveR
import T20.Five.CapFiveInv0
import T20.Five.CapFiveInv1
noncomputable section
namespace T20.Five.Price
open T20.Valence Curves
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
theorem invH (t : ℝ) : archive.data.inv.approx t = GeometryRadial.CapFiveInv0.H (GeometryRadial.arg t) := by
  have coords : archive.data.inv.arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show archive.data.inv.lo=0 by rfl,show archive.data.inv.hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([224727752076991, 306802769793664, 185302226529127, 106197179474353, 59096747145428, 32270632216464, 17391120799295, 9281639070218, 4916728592163, 2589135631362, 1356885202772, 708270991950, 368465770061, 191139035276, 98906663580, 51069523738, 26318849127, 13540038594, 6954155681, 3564481526, 1820211018, 919420329, 446123201, 180827557]:List ℤ)/(2:ℝ)^48=_
  norm_num [direct,GeometryRadial.CapFiveInv0.H] <;> ring
theorem invErr : archive.data.inv.loss=(441782067/281474976710656) := by change (441782067:ℝ)/2^48=_; norm_num
theorem radH (t : ℝ) : (archive.data.rad 2).approx t = GeometryRadial.CapFiveR.H (GeometryRadial.arg t) := by
  have coords : (archive.data.rad 2).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (archive.data.rad 2).lo=0 by rfl,show (archive.data.rad 2).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([226534471379542, 117328155361005, 44554984868462, 18696751801223, 8220106637341, 3713954304443, 1708948417760, 795570315233, 372927224810, 176246114941, 83788442452, 40022844815, 19192524224, 9233941149, 4455166761, 2154749209, 1044361624, 507124380, 246653560, 120131299, 58560221, 28525466, 13797977, 6451574, 2547420]:List ℤ)/(2:ℝ)^48=_
  norm_num [direct,GeometryRadial.CapFiveR.H] <;> ring
theorem radErr : (archive.data.rad 2).loss=(1391627/70368744177664) := by change (5566508:ℝ)/2^48=_; norm_num
theorem coef (t : ℝ) : archive.data.weight 1 1 t=GeometryRadial.CapFiveR.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([51961505243, 30370751641, -5285801491, -3664748673, -7011429451, -649836748, -5483353555]:List ℤ)/(2:ℝ)^48=_
  norm_num [direct,GeometryRadial.CapFiveR.L1] <;> ring
theorem radial (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    (archive.data.rad 2).approx t-(archive.data.rad 2).loss ≤
      (1-(1+t)*archive.data.weight 1 1 t)*(Real.sqrt (2-2*t))⁻¹ := by
  have h := GeometryRadial.chord_bounds ht
  have p := GeometryRadial.CapFiveR.checked h.1 h.2.1
  rw [show 1-(Real.sqrt (2-2*t))^2/2=t by rw [Real.sq_sqrt (by linarith [ht.2])]; ring] at p
  rw [radH,radErr,coef,←div_eq_mul_inv]
  apply (le_div_iff₀ h.2.2).mpr
  change 0≤1-(1+t)/2*(GeometryRadial.CapFiveR.L1 (GeometryRadial.arg t)+GeometryRadial.CapFiveR.L1 (GeometryRadial.arg t))-_ at p
  linarith only [p]
theorem inverse (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    |archive.data.inv.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ archive.data.inv.loss := by
  rw [invH,invErr,abs_sub_comm]
  let r := Real.sqrt (2-2*t)
  have h := GeometryRadial.chord_bounds ht
  have hl := GeometryRadial.CapFiveInv0.checked (r:=r) h.1 h.2.1
  have hu := GeometryRadial.CapFiveInv1.checked (r:=r) h.1 h.2.1
  change 0≤r^3*(GeometryRadial.CapFiveInv0.H (GeometryRadial.arg (1-r^2/2))+(441782067/281474976710656))-1 at hu
  have e : 1-r^2/2=t := (by dsimp [r]; rw [Real.sq_sqrt (by linarith [ht.2])]; ring)
  rw [e] at hl hu
  have pos : 0<r^3 := pow_pos h.2.2 3
  have h₁ : GeometryRadial.CapFiveInv0.H (GeometryRadial.arg t)-(441782067/281474976710656) ≤ 1/r^3 :=
    (le_div_iff₀ pos).mpr (by linarith only [hl])
  have h₂ : 1/r^3≤GeometryRadial.CapFiveInv0.H (GeometryRadial.arg t)+(441782067/281474976710656) :=
    (div_le_iff₀ pos).mpr (by linarith only [hu])
  change |r⁻¹^3-GeometryRadial.CapFiveInv0.H (GeometryRadial.arg t)|≤(441782067/281474976710656)
  rw [inv_pow,← one_div,abs_le]
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
end T20.Five.Price
