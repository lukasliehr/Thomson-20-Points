import T20.GeometryValCurveLink
import T20.GeometryPolePrices
import T20.GeometryPoleData
noncomputable section
namespace T20.Valence
open T20.Separation T20.Curves
namespace TwoCurves
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
theorem invH (t : ℝ) : two.inv.approx t = GeometryRadial.Inverse0.H (GeometryRadial.arg t) := by
  have coords : two.inv.arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show two.inv.lo=0 by rfl,show two.inv.hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([224727752076991, 306802769793664, 185302226529127, 106197179474353, 59096747145428, 32270632216464, 17391120799295, 9281639070218, 4916728592163, 2589135631362, 1356885202772, 708270991950, 368465770061, 191139035276, 98906663580, 51069523738, 26318849127, 13540038594, 6954155681, 3564481526, 1820211018, 919420329, 446123201, 180827557]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Inverse0.H] <;> ring
theorem invErr : two.inv.loss = (441782067/281474976710656) := by change (441782067:ℝ)/2^48 = _; norm_num
theorem rad0H (t : ℝ) : (two.rad 0).approx t = GeometryRadial.Two0.H (GeometryRadial.arg t) := by
  have coords : (two.rad 0).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (two.rad 0).lo=0 by rfl,show (two.rad 0).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([254046724163400, 162595950554931, 71277640003492, 23758373540239, -3525028027653, 3209094962523, 16791458259732, 6205838371199, -2264652364376, -198507546234, -13730178090, 9338014021, 8565085830, 5333732033, 2967731027, 1571973040, 811520137, 412745375, 207991151, 104172672, 51939852, 25772517, 12656006, 5987815, 2382917]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Two0.H] <;> ring
theorem rad0Err : (two.rad 0).loss = (5346741/281474976710656) := by change (5346741:ℝ)/2^48 = _; norm_num
theorem rad1H (t : ℝ) : (two.rad 1).approx t = GeometryRadial.Two1.H (GeometryRadial.arg t) := by
  have coords : (two.rad 1).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (two.rad 1).lo=0 by rfl,show (two.rad 1).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([249148834192344, 149457265497851, 59543780263135, 27854667274634, 14281819428287, 7574704808437, 3944858741866, 1905776968047, 868296805429, 374792931453, 171522366678, 80012805793, 37735812068, 17930081704, 8566624764, 4110667890, 1979398819, 955902788, 462756335, 224472942, 109038397, 52950710, 25544688, 11918173, 4698932]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Two1.H] <;> ring
theorem rad1Err : (two.rad 1).loss = (10188845/281474976710656) := by change (10188845:ℝ)/2^48 = _; norm_num
theorem rad2H (t : ℝ) : (two.rad 2).approx t = GeometryRadial.Two2.H (GeometryRadial.arg t) := by
  have coords : (two.rad 2).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (two.rad 2).lo=0 by rfl,show (two.rad 2).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([242924626743405, 137930988573777, 50012418242096, 20214664620450, 8437598732347, 3582469275015, 1610347893625, 782393165179, 385891065619, 181315124701, 86376219187, 41349188981, 19865185862, 9572114932, 4624144829, 2238834197, 1086085560, 527788768, 256874489, 125181823, 61053266, 29753188, 14397428, 6734004, 2659520]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Two2.H] <;> ring
theorem rad2Err : (two.rad 2).loss = (5814895/281474976710656) := by change (5814895:ℝ)/2^48 = _; norm_num
theorem weight00 (t : ℝ) : two.weight 2 0 t = GeometryRadial.Two0.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-17928365402105, -23094710540228, -25763331146331, -392283544225, 38230677029767, 24232398647501, -70058558907512, 26818224455742]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Two0.L1] <;> ring
theorem weight01 (t : ℝ) : two.weight 0 2 t = GeometryRadial.Two0.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-21000939618561, -3816914776594, -2807865916362, -2847491619681, -2112571801233, -1251376496645, -161318726164, -110881116982]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Two0.L2] <;> ring
theorem radial0 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (two.rad 0).approx t-(two.rad 0).loss ≤
      (1-(1+t)*(two.weight 2 0 t+two.weight 0 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad0H,rad0Err,weight00,weight01]
  convert GeometryRadial.Two0_price ht using 1 <;> unfold coul <;> ring
theorem weight10 (t : ℝ) : two.weight 2 1 t = GeometryRadial.Two1.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-20938768305081, -6546673065770, -1463832100144, -3069955228787, -797458369417, -1577438704611, -707860625977, -386210351488]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Two1.L1] <;> ring
theorem weight11 (t : ℝ) : two.weight 1 2 t = GeometryRadial.Two1.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-21000939618561, -3816914776594, -2807865916362, -2847491619681, -2112571801233, -1251376496645, -161318726164, -110881116982]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Two1.L2] <;> ring
theorem radial1 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (two.rad 1).approx t-(two.rad 1).loss ≤
      (1-(1+t)*(two.weight 2 1 t+two.weight 1 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad1H,rad1Err,weight10,weight11]
  convert GeometryRadial.Two1_price ht using 1 <;> unfold coul <;> ring
theorem weight20 (t : ℝ) : two.weight 0 1 t = GeometryRadial.Two2.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-18454779834280, 226119036992, 719506873243, 371296162619, 445026446251, 217341640377, 94854035125, -36018609714]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Two2.L1] <;> ring
theorem weight21 (t : ℝ) : two.weight 1 0 t = GeometryRadial.Two2.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-18454779834280, 226119036992, 719506873243, 371296162619, 445026446251, 217341640377, 94854035125, -36018609714]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Two2.L2] <;> ring
theorem radial2 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (two.rad 2).approx t-(two.rad 2).loss ≤
      (1-(1+t)*(two.weight 0 1 t+two.weight 1 0 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad2H,rad2Err,weight20,weight21]
  convert GeometryRadial.Two2_price ht using 1 <;> unfold coul <;> ring
theorem inverse (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
  |two.inv.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ two.inv.loss := by
  rw [invH,invErr,abs_sub_comm]
  exact GeometryRadial.inverse_error ht

theorem radial (a b : Cl) (hn : ¬(a=2 ∧ b=2)) (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    (two.rad (edge a b)).approx t-(two.rad (edge a b)).loss ≤
      (1-(1+t)*(two.weight a b t+two.weight b a t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  fin_cases a <;> fin_cases b
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial0 ht
    rwa [add_comm (two.weight 2 0 t)] at h
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial1 ht
    rwa [add_comm (two.weight 2 1 t)] at h
  · exact radial0 ht
  · exact radial1 ht
  · exact (hn ⟨rfl,rfl⟩).elim
end TwoCurves
end T20.Valence
