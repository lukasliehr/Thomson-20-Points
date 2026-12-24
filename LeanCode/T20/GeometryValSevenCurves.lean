import T20.GeometryValCurveLink
noncomputable section
namespace T20.Valence
open T20.Separation T20.Curves
namespace SevenCurves
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
theorem invH (t : ℝ) : seven.inv.approx t = GeometryRadial.Inverse0.H (GeometryRadial.arg t) := by
  have coords : seven.inv.arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show seven.inv.lo=0 by rfl,show seven.inv.hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([224727752076991, 306802769793664, 185302226529127, 106197179474353, 59096747145428, 32270632216464, 17391120799295, 9281639070218, 4916728592163, 2589135631362, 1356885202772, 708270991950, 368465770061, 191139035276, 98906663580, 51069523738, 26318849127, 13540038594, 6954155681, 3564481526, 1820211018, 919420329, 446123201, 180827557]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Inverse0.H] <;> ring
theorem invErr : seven.inv.loss = (441782067/281474976710656) := by change (441782067:ℝ)/2^48 = _; norm_num
theorem rad0H (t : ℝ) : (seven.rad 0).approx t = GeometryRadial.Seven0.H (GeometryRadial.arg t) := by
  have coords : (seven.rad 0).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (seven.rad 0).lo=0 by rfl,show (seven.rad 0).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([249506628065727, 105141163017608, 19788408485360, 38907536482422, 2858507844990, -6388258933322, 6540648153580, 553291616647, 381062157029, 182745189245, 86576292357, 41152363781, 19650035679, 9421202711, 4532727997, 2187227924, 1058092292, 512976281, 249164527, 121214739, 59029769, 28729525, 13886497, 6489113, 2561207]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Seven0.H] <;> ring
theorem rad0Err : (seven.rad 0).loss = (1397111/70368744177664) := by change (5588444:ℝ)/2^48 = _; norm_num
theorem rad1H (t : ℝ) : (seven.rad 1).approx t = GeometryRadial.Seven1.H (GeometryRadial.arg t) := by
  have coords : (seven.rad 1).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (seven.rad 1).lo=0 by rfl,show (seven.rad 1).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([230271945974267, 122924753814730, 46173441581307, 17459375787260, 5309307979636, 2196781018073, 2552620094982, 1350146750919, 519698505218, 230999628588, 106375801016, 49816954396, 23567849121, 11227566355, 5376403607, 2584916138, 1246852609, 603054370, 292336442, 141977720, 69041029, 33560002, 16204020, 7565545, 2984308]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Seven1.H] <;> ring
theorem rad1Err : (seven.rad 1).loss = (811661/35184372088832) := by change (6493288:ℝ)/2^48 = _; norm_num
theorem rad2H (t : ℝ) : (seven.rad 2).approx t = GeometryRadial.Seven2.H (GeometryRadial.arg t) := by
  have coords : (seven.rad 2).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (seven.rad 2).lo=0 by rfl,show (seven.rad 2).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([227647258269727, 118808669404245, 45075987128397, 18911068082008, 8305959763016, 3749229745184, 1722832913762, 800973830817, 375887878224, 177697953461, 84490678466, 40361652953, 19356054476, 9312975993, 4493425969, 2173300107, 1053370655, 511505961, 248787427, 121171709, 59067848, 28772928, 13917753, 6507607, 2569553]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Seven2.H] <;> ring
theorem rad2Err : (seven.rad 2).loss = (1403671/70368744177664) := by change (5614684:ℝ)/2^48 = _; norm_num
theorem weight00 (t : ℝ) : seven.weight 2 0 t = GeometryRadial.Seven0.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-144400768858390, 123512975755270, 146958755380033, -257398167399686, 174096327826952, -61898328161216, 8197392662491]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Seven0.L1] <;> ring
theorem weight01 (t : ℝ) : seven.weight 0 2 t = GeometryRadial.Seven0.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-1904623496905, 1530908686833, 4605654839144, 4884105834749, 4675145737156, 2206928071862, -1478735042902]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Seven0.L2] <;> ring
theorem radial0 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (seven.rad 0).approx t-(seven.rad 0).loss ≤
      (1-(1+t)*(seven.weight 2 0 t+seven.weight 0 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad0H,rad0Err,weight00,weight01]
  convert GeometryRadial.Seven0_price ht using 1 <;> unfold coul <;> ring
theorem weight10 (t : ℝ) : seven.weight 2 1 t = GeometryRadial.Seven1.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([4037988776938, -21062943253044, 8666734656134, -14861871364432, 9146524794268, -4511697499208, -1005981154524]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Seven1.L1] <;> ring
theorem weight11 (t : ℝ) : seven.weight 1 2 t = GeometryRadial.Seven1.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-1904623496905, 1530908686833, 4605654839144, 4884105834749, 4675145737156, 2206928071862, -1478735042902]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Seven1.L2] <;> ring
theorem radial1 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (seven.rad 1).approx t-(seven.rad 1).loss ≤
      (1-(1+t)*(seven.weight 2 1 t+seven.weight 1 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad1H,rad1Err,weight10,weight11]
  convert GeometryRadial.Seven1_price ht using 1 <;> unfold coul <;> ring
theorem weight20 (t : ℝ) : seven.weight 0 1 t = GeometryRadial.Seven2.L1 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-1111097669938, -67704097537, -48659057500, -11194345569, 689217546, -3528673723, -506263597]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Seven2.L1] <;> ring
theorem weight21 (t : ℝ) : seven.weight 1 0 t = GeometryRadial.Seven2.L2 (GeometryRadial.arg t) := by
  rw [Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-1111097669938, -67704097537, -48659057500, -11194345569, 689217546, -3528673723, -506263597]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Seven2.L2] <;> ring
theorem radial2 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (seven.rad 2).approx t-(seven.rad 2).loss ≤
      (1-(1+t)*(seven.weight 0 1 t+seven.weight 1 0 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad2H,rad2Err,weight20,weight21]
  convert GeometryRadial.Seven2_price ht using 1 <;> unfold coul <;> ring
theorem inverse (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
  |seven.inv.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ seven.inv.loss := by
  rw [invH,invErr,abs_sub_comm]
  exact GeometryRadial.inverse_error ht

theorem radial (a b : Cl) (hn : ¬(a=2 ∧ b=2)) (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    (seven.rad (edge a b)).approx t-(seven.rad (edge a b)).loss ≤
      (1-(1+t)*(seven.weight a b t+seven.weight b a t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  fin_cases a <;> fin_cases b
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial0 ht
    rwa [add_comm (seven.weight 2 0 t)] at h
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial1 ht
    rwa [add_comm (seven.weight 2 1 t)] at h
  · exact radial0 ht
  · exact radial1 ht
  · exact (hn ⟨rfl,rfl⟩).elim
end SevenCurves
end T20.Valence
