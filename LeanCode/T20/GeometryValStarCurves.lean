import T20.GeometryValCurveLink
import T20.GeometryPolePrices
import T20.GeometryPoleData
noncomputable section
namespace T20.Valence
open T20.Separation T20.Curves
namespace StarCurves
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
theorem invH (t : ℝ) : star.inv.approx t = GeometryRadial.Inverse0.H (GeometryRadial.arg t) := by
  have coords : star.inv.arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show star.inv.lo=0 by rfl,show star.inv.hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([224727752076991, 306802769793664, 185302226529127, 106197179474353, 59096747145428, 32270632216464, 17391120799295, 9281639070218, 4916728592163, 2589135631362, 1356885202772, 708270991950, 368465770061, 191139035276, 98906663580, 51069523738, 26318849127, 13540038594, 6954155681, 3564481526, 1820211018, 919420329, 446123201, 180827557]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Inverse0.H] <;> ring
theorem invErr : star.inv.loss = (441782067/281474976710656) := by change (441782067:ℝ)/2^48 = _; norm_num
theorem rad0H (t : ℝ) : (star.rad 0).approx t = GeometryRadial.Star0.H (GeometryRadial.arg t) := by
  have coords : (star.rad 0).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (star.rad 0).lo=0 by rfl,show (star.rad 0).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([294260099569680, 161819828202260, -36475040181486, -34920706956898, 75392063368203, 67838507784992, -23577878667716, -17946027431149, 9292500144412, 1815173926228, 631961599890, 256198684645, 110929888591, 49758744877, 22807764974, 10606554022, 4983533077, 2359600688, 1123874990, 537797101, 258236540, 124172193, 59405140, 27530485, 10804865]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Star0.H] <;> ring
theorem rad0Err : (star.rad 0).loss = (23021171/281474976710656) := by change (23021171:ℝ)/2^48 = _; norm_num
theorem rad1H (t : ℝ) : (star.rad 1).approx t = GeometryRadial.Star1.H (GeometryRadial.arg t) := by
  have coords : (star.rad 1).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (star.rad 1).lo=0 by rfl,show (star.rad 1).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([236474326816179, 134249219956086, 57688494670022, 30458663531085, 18475422587008, 11334560608584, 6113776369526, 2883711344370, 1283586321816, 538128514035, 242495764893, 111934147666, 52379241615, 24736855271, 11761091682, 5620841696, 2697460018, 1298929599, 627258017, 303611648, 147200466, 71363526, 34377646, 16020269, 6311093]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Star1.H] <;> ring
theorem rad1Err : (star.rad 1).loss = (213031/4398046511104) := by change (13633984:ℝ)/2^48 = _; norm_num
theorem rad2H (t : ℝ) : (star.rad 2).approx t = GeometryRadial.Star2.H (GeometryRadial.arg t) := by
  have coords : (star.rad 2).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (star.rad 2).lo=0 by rfl,show (star.rad 2).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([228871351717803, 120219599656335, 45196305959686, 18726949039299, 8084806034108, 3559835124490, 1580061393803, 716624491598, 338897226278, 164133347960, 78740300990, 37810755889, 18196374121, 8777368836, 4243274929, 2055489099, 997524341, 484894546, 236052616, 115056245, 56123432, 27354180, 13237935, 6192188, 2445669]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Star2.H] <;> ring
theorem rad2Err : (star.rad 2).loss = (5350547/281474976710656) := by change (5350547:ℝ)/2^48 = _; norm_num
theorem weight00 (t : ℝ) : star.weight 2 0 t = GeometryRadial.Star0.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-167333872653257, -21741665421644, 213797087795993, 165580727476097, -174520621638160, -225799833985324, 274988575494544, -82774377558010]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Star0.L1] <;> ring
theorem weight01 (t : ℝ) : star.weight 0 2 t = GeometryRadial.Star0.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-8505752421963, -9190938412908, -6586749590709, -6689454185216, -4780974332745, -3375850124771, -204799203893, 49285878864]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Star0.L2] <;> ring
theorem radial0 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (star.rad 0).approx t-(star.rad 0).loss ≤
      (1-(1+t)*(star.weight 2 0 t+star.weight 0 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad0H,rad0Err,weight00,weight01]
  convert GeometryRadial.Star0_price ht using 1 <;> unfold coul <;> ring
theorem weight10 (t : ℝ) : star.weight 2 1 t = GeometryRadial.Star1.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-4641355415811, -107515227531, -1850469609616, -2593111633531, -3645236340221, -3531369383259, -1520025523073, -937066863540]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Star1.L1] <;> ring
theorem weight11 (t : ℝ) : star.weight 1 2 t = GeometryRadial.Star1.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-8505752421963, -9190938412908, -6586749590709, -6689454185216, -4780974332745, -3375850124771, -204799203893, 49285878864]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Star1.L2] <;> ring
theorem radial1 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (star.rad 1).approx t-(star.rad 1).loss ≤
      (1-(1+t)*(star.weight 2 1 t+star.weight 1 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad1H,rad1Err,weight10,weight11]
  convert GeometryRadial.Star1_price ht using 1 <;> unfold coul <;> ring
theorem weight20 (t : ℝ) : star.weight 0 1 t = GeometryRadial.Star2.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-2625246893337, 84381541018, 140696038962, 185140056679, 98301465342, 85153748273, 58952391119, 28861863793]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Star2.L1] <;> ring
theorem weight21 (t : ℝ) : star.weight 1 0 t = GeometryRadial.Star2.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-2625246893337, 84381541018, 140696038962, 185140056679, 98301465342, 85153748273, 58952391119, 28861863793]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Star2.L2] <;> ring
theorem radial2 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (star.rad 2).approx t-(star.rad 2).loss ≤
      (1-(1+t)*(star.weight 0 1 t+star.weight 1 0 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad2H,rad2Err,weight20,weight21]
  convert GeometryRadial.Star2_price ht using 1 <;> unfold coul <;> ring
theorem inverse (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
  |star.inv.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ star.inv.loss := by
  rw [invH,invErr,abs_sub_comm]
  exact GeometryRadial.inverse_error ht

theorem radial (a b : Cl) (hn : ¬(a=2 ∧ b=2)) (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    (star.rad (edge a b)).approx t-(star.rad (edge a b)).loss ≤
      (1-(1+t)*(star.weight a b t+star.weight b a t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  fin_cases a <;> fin_cases b
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial0 ht
    rwa [add_comm (star.weight 2 0 t)] at h
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial1 ht
    rwa [add_comm (star.weight 2 1 t)] at h
  · exact radial0 ht
  · exact radial1 ht
  · exact (hn ⟨rfl,rfl⟩).elim
end StarCurves
end T20.Valence
