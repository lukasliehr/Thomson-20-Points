import T20.GeometryValCurveLink
noncomputable section
namespace T20.Valence
open T20.Separation T20.Curves
namespace LowCurves
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
theorem invH (t : ℝ) : low.inv.approx t = GeometryRadial.Inverse0.H (GeometryRadial.arg t) := by
  have coords : low.inv.arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show low.inv.lo=0 by rfl,show low.inv.hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([224727752076991, 306802769793664, 185302226529127, 106197179474353, 59096747145428, 32270632216464, 17391120799295, 9281639070218, 4916728592163, 2589135631362, 1356885202772, 708270991950, 368465770061, 191139035276, 98906663580, 51069523738, 26318849127, 13540038594, 6954155681, 3564481526, 1820211018, 919420329, 446123201, 180827557]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Inverse0.H] <;> ring
theorem invErr : low.inv.loss = (441782067/281474976710656) := by change (441782067:ℝ)/2^48 = _; norm_num
theorem rad0H (t : ℝ) : (low.rad 0).approx t = GeometryRadial.Low0.H (GeometryRadial.arg t) := by
  have coords : (low.rad 0).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (low.rad 0).lo=0 by rfl,show (low.rad 0).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([253351985572861, 153076079697836, 57653215204744, 25972670766134, 12924798996078, 7095384249254, 4248320464283, 1826157578850, 766658365327, 346466969849, 160361020555, 75213387856, 35588535877, 16947371895, 8110223800, 3896496136, 1878118598, 907721132, 439725662, 213422216, 103720865, 50389540, 24317809, 11349040, 4475424]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Low0.H] <;> ring
theorem rad0Err : (low.rad 0).loss = (4856189/140737488355328) := by change (9712378:ℝ)/2^48 = _; norm_num
theorem rad1H (t : ℝ) : (low.rad 1).approx t = GeometryRadial.Low1.H (GeometryRadial.arg t) := by
  have coords : (low.rad 1).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (low.rad 1).lo=0 by rfl,show (low.rad 1).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([249599659500820, 145962394616458, 51962411713980, 22213868918399, 10521481165813, 5559851051611, 3459216459548, 1509206640472, 638274202490, 289916213740, 134679891349, 63344081593, 30037823898, 14329303788, 6867295877, 3303360262, 1593877295, 771031845, 373800240, 181549140, 88284206, 42913036, 20719316, 9673336, 3815628]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Low1.H] <;> ring
theorem rad1Err : (low.rad 1).loss = (4146381/140737488355328) := by change (8292762:ℝ)/2^48 = _; norm_num
theorem rad2H (t : ℝ) : (low.rad 2).approx t = GeometryRadial.Low2.H (GeometryRadial.arg t) := by
  have coords : (low.rad 2).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (low.rad 2).lo=0 by rfl,show (low.rad 2).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([251351184869364, 150627195663592, 57080455071824, 24870409816543, 11540325186265, 5528629737776, 2624567743102, 1203786464624, 542879613178, 252655931822, 119007742059, 56485247424, 26959885804, 12923934882, 6217424787, 2999924902, 1451115021, 703450223, 341646479, 166187726, 80922018, 39380092, 19032502, 8893013, 3509778]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Low2.H] <;> ring
theorem rad2Err : (low.rad 2).loss = (3822797/140737488355328) := by change (7645594:ℝ)/2^48 = _; norm_num
theorem weight00 (t : ℝ) : low.weight 2 0 t = GeometryRadial.Low0.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-24720210485909, -14006620531715, 11890850344308, -8919822726649, 7537145647040, -2526879578222, -469514156539]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Low0.L1] <;> ring
theorem weight01 (t : ℝ) : low.weight 0 2 t = GeometryRadial.Low0.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-25535386609144, -1720222222253, -2305926066812, -3426238194151, -3194701228884, -3152050586941, -762147653899]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Low0.L2] <;> ring
theorem radial0 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (low.rad 0).approx t-(low.rad 0).loss ≤
      (1-(1+t)*(low.weight 2 0 t+low.weight 0 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad0H,rad0Err,weight00,weight01]
  convert GeometryRadial.Low0_price ht using 1 <;> unfold coul <;> ring
theorem weight10 (t : ℝ) : low.weight 2 1 t = GeometryRadial.Low1.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-21800269061275, -7434098915521, 16791071152445, -6989794753139, 8999314250706, -1338262421814, -259838517946]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Low1.L1] <;> ring
theorem weight11 (t : ℝ) : low.weight 1 2 t = GeometryRadial.Low1.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-25535386609144, -1720222222253, -2305926066812, -3426238194151, -3194701228884, -3152050586941, -762147653899]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Low1.L2] <;> ring
theorem radial1 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (low.rad 1).approx t-(low.rad 1).loss ≤
      (1-(1+t)*(low.weight 2 1 t+low.weight 1 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad1H,rad1Err,weight10,weight11]
  convert GeometryRadial.Low1_price ht using 1 <;> unfold coul <;> ring
theorem weight20 (t : ℝ) : low.weight 0 1 t = GeometryRadial.Low2.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-25808065064754, -1986310771773, -1490441435187, -814345895213, -665043554329, -340419748577, -160484867756]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Low2.L1] <;> ring
theorem weight21 (t : ℝ) : low.weight 1 0 t = GeometryRadial.Low2.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-25808065064754, -1986310771773, -1490441435187, -814345895213, -665043554329, -340419748577, -160484867756]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Low2.L2] <;> ring
theorem radial2 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (low.rad 2).approx t-(low.rad 2).loss ≤
      (1-(1+t)*(low.weight 0 1 t+low.weight 1 0 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad2H,rad2Err,weight20,weight21]
  convert GeometryRadial.Low2_price ht using 1 <;> unfold coul <;> ring
theorem inverse (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
  |low.inv.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ low.inv.loss := by
  rw [invH,invErr,abs_sub_comm]
  exact GeometryRadial.inverse_error ht

theorem radial (a b : Cl) (hn : ¬(a=2 ∧ b=2)) (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    (low.rad (edge a b)).approx t-(low.rad (edge a b)).loss ≤
      (1-(1+t)*(low.weight a b t+low.weight b a t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  fin_cases a <;> fin_cases b
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial0 ht
    rwa [add_comm (low.weight 2 0 t)] at h
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial1 ht
    rwa [add_comm (low.weight 2 1 t)] at h
  · exact radial0 ht
  · exact radial1 ht
  · exact (hn ⟨rfl,rfl⟩).elim
end LowCurves
end T20.Valence
