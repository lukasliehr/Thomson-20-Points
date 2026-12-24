import T20.GeometryValCurveLink
noncomputable section
namespace T20.Valence
open T20.Separation T20.Curves
namespace HighCurves
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
theorem invH (t : ℝ) : high.inv.approx t = GeometryRadial.Inverse0.H (GeometryRadial.arg t) := by
  have coords : high.inv.arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show high.inv.lo=0 by rfl,show high.inv.hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([224727752076991, 306802769793664, 185302226529127, 106197179474353, 59096747145428, 32270632216464, 17391120799295, 9281639070218, 4916728592163, 2589135631362, 1356885202772, 708270991950, 368465770061, 191139035276, 98906663580, 51069523738, 26318849127, 13540038594, 6954155681, 3564481526, 1820211018, 919420329, 446123201, 180827557]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Inverse0.H] <;> ring
theorem invErr : high.inv.loss = (441782067/281474976710656) := by change (441782067:ℝ)/2^48 = _; norm_num
theorem rad0H (t : ℝ) : (high.rad 0).approx t = GeometryRadial.High0.H (GeometryRadial.arg t) := by
  have coords : (high.rad 0).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (high.rad 0).lo=0 by rfl,show (high.rad 0).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([234406744134568, 113267509158078, 39985690618441, 20097250892311, 2230511336188, 4015852505872, 2080946003598, 849251085890, 385596153163, 179557877856, 84651159419, 40220152383, 19216721116, 9221089363, 4440059733, 2144089780, 1037897296, 503471339, 244669280, 119079760, 58012310, 28243850, 13655727, 6382797, 2519657]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.High0.H] <;> ring
theorem rad0Err : (high.rad 0).loss = (5501503/281474976710656) := by change (5501503:ℝ)/2^48 = _; norm_num
theorem rad1H (t : ℝ) : (high.rad 1).approx t = GeometryRadial.High1.H (GeometryRadial.arg t) := by
  have coords : (high.rad 1).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (high.rad 1).lo=0 by rfl,show (high.rad 1).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([229552247180103, 120335637517268, 42180546771547, 14020833057040, 5268118057295, 3354650909489, 2015669012361, 824436935557, 375653455519, 175313509558, 82770875419, 39367429178, 18823783490, 9037924395, 4353933391, 2103316412, 1018489303, 494191930, 240216131, 116936180, 56978126, 27744656, 13416169, 6271512, 2475912]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.High1.H] <;> ring
theorem rad1Err : (high.rad 1).loss = (2703979/140737488355328) := by change (5407958:ℝ)/2^48 = _; norm_num
theorem rad2H (t : ℝ) : (high.rad 2).approx t = GeometryRadial.High2.H (GeometryRadial.arg t) := by
  have coords : (high.rad 2).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (high.rad 2).lo=0 by rfl,show (high.rad 2).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([226983812833881, 117917461834340, 44747086769947, 18767578547307, 8245598451014, 3722462356674, 1710068681537, 795163116502, 373246776169, 176467377254, 83911067493, 40086658433, 19224868424, 9250121339, 4463203204, 2158724429, 1046323232, 508090988, 247129479, 120365503, 58675403, 28582001, 13825501, 6464511, 2552547]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.High2.H] <;> ring
theorem rad2Err : (high.rad 2).loss = (1394449/70368744177664) := by change (5577796:ℝ)/2^48 = _; norm_num
theorem weight00 (t : ℝ) : high.weight 2 0 t = GeometryRadial.High0.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-133307834497062, 222188150763097, -125855637282918, 44525850010690, -5652917187159, -2405025411313]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.High0.L1] <;> ring
theorem weight01 (t : ℝ) : high.weight 0 2 t = GeometryRadial.High0.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-5430713391064, -1380617641656, 3242348030505, 6705256218745, 1460621832529, -519533201908]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.High0.L2] <;> ring
theorem radial0 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (high.rad 0).approx t-(high.rad 0).loss ≤
      (1-(1+t)*(high.weight 2 0 t+high.weight 0 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad0H,rad0Err,weight00,weight01]
  convert GeometryRadial.High0_price ht using 1 <;> unfold coul <;> ring
theorem weight10 (t : ℝ) : high.weight 2 1 t = GeometryRadial.High1.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([34860707395, -3104682627830, 2364220143259, -73529495684, 2486908899855, -2665452124069]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.High1.L1] <;> ring
theorem weight11 (t : ℝ) : high.weight 1 2 t = GeometryRadial.High1.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-5430713391064, -1380617641656, 3242348030505, 6705256218745, 1460621832529, -519533201908]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.High1.L2] <;> ring
theorem radial1 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (high.rad 1).approx t-(high.rad 1).loss ≤
      (1-(1+t)*(high.weight 2 1 t+high.weight 1 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad1H,rad1Err,weight10,weight11]
  convert GeometryRadial.High1_price ht using 1 <;> unfold coul <;> ring
theorem weight20 (t : ℝ) : high.weight 0 1 t = GeometryRadial.High2.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-424119878625, -4557803319, -8247553790, -1086127500, -975585077, -1867997806]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.High2.L1] <;> ring
theorem weight21 (t : ℝ) : high.weight 1 0 t = GeometryRadial.High2.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-424119878625, -4557803319, -8247553790, -1086127500, -975585077, -1867997806]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.High2.L2] <;> ring
theorem radial2 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (high.rad 2).approx t-(high.rad 2).loss ≤
      (1-(1+t)*(high.weight 0 1 t+high.weight 1 0 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad2H,rad2Err,weight20,weight21]
  convert GeometryRadial.High2_price ht using 1 <;> unfold coul <;> ring
theorem inverse (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
  |high.inv.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ high.inv.loss := by
  rw [invH,invErr,abs_sub_comm]
  exact GeometryRadial.inverse_error ht

theorem radial (a b : Cl) (hn : ¬(a=2 ∧ b=2)) (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    (high.rad (edge a b)).approx t-(high.rad (edge a b)).loss ≤
      (1-(1+t)*(high.weight a b t+high.weight b a t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  fin_cases a <;> fin_cases b
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial0 ht
    rwa [add_comm (high.weight 2 0 t)] at h
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial1 ht
    rwa [add_comm (high.weight 2 1 t)] at h
  · exact radial0 ht
  · exact radial1 ht
  · exact (hn ⟨rfl,rfl⟩).elim
end HighCurves
end T20.Valence
