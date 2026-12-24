import T20.SpokePrices
import T20.SpokeNine
noncomputable section
namespace T20.Spoke
open T20.Separation T20.Curves T20.Valence
namespace NineCurves
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
theorem invH (t : ℝ) : nine.inv.approx t = GeometryRadial.Inverse0.H (GeometryRadial.arg t) := by
  have coords : nine.inv.arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show nine.inv.lo=0 by rfl,show nine.inv.hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([224727752076991, 306802769793664, 185302226529127, 106197179474353, 59096747145428, 32270632216464, 17391120799295, 9281639070218, 4916728592163, 2589135631362, 1356885202772, 708270991950, 368465770061, 191139035276, 98906663580, 51069523738, 26318849127, 13540038594, 6954155681, 3564481526, 1820211018, 919420329, 446123201, 180827557]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Inverse0.H] <;> ring
theorem invErr : nine.inv.loss = (441782067/281474976710656) := by change (441782067:ℝ)/2^48 = _; norm_num
theorem rad0H (t : ℝ) : (nine.rad 0).approx t = GeometryRadial.Nine0.H (GeometryRadial.arg t) := by
  have coords : (nine.rad 0).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (nine.rad 0).lo=0 by rfl,show (nine.rad 0).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([227280351298266, 114242825321590, 37026185938652, 14791888998655, 5835897078052, 2042603472991, 2297199481548, 892805729294, 390511495019, 179760621892, 84259108255, 39895383078, 19017576921, 9110504423, 4381400933, 2113736877, 1022421363, 495654174, 240745176, 117118472, 57035434, 27759314, 13417788, 6270201, 2474838]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Nine0.H] <;> ring
theorem rad0Err : (nine.rad 0).loss = (5401293/281474976710656) := by change (5401293:ℝ)/2^48 = _; norm_num
theorem rad1H (t : ℝ) : (nine.rad 1).approx t = GeometryRadial.Nine1.H (GeometryRadial.arg t) := by
  have coords : (nine.rad 1).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (nine.rad 1).lo=0 by rfl,show (nine.rad 1).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([227671697885623, 117871892258312, 42645238087543, 16504859119403, 7596687807216, 4442893113457, 2456934036544, 1148272767311, 486385905108, 221875598637, 103414473008, 48763059831, 23169904180, 11070915536, 5312796375, 2558460811, 1235636360, 598223953, 290228887, 141048038, 68627152, 33374475, 16120758, 7529017, 2970522]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Nine1.H] <;> ring
theorem rad1Err : (nine.rad 1).loss = (6468039/281474976710656) := by change (6468039:ℝ)/2^48 = _; norm_num
theorem rad2H (t : ℝ) : (nine.rad 2).approx t = GeometryRadial.Nine2.H (GeometryRadial.arg t) := by
  have coords : (nine.rad 2).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (nine.rad 2).lo=0 by rfl,show (nine.rad 2).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([226805685736011, 117696671155668, 44696969857566, 18764507692372, 8258082913682, 3733144390297, 1714124144405, 797109646334, 373904469773, 176732812960, 84024447622, 40136645999, 19247372828, 9260406180, 4467957268, 2160941630, 1047364744, 508583126, 247363173, 120476928, 58728699, 28607528, 13837667, 6470130, 2554747]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Nine2.H] <;> ring
theorem rad2Err : (nine.rad 2).loss = (5582429/281474976710656) := by change (5582429:ℝ)/2^48 = _; norm_num
theorem weight00 (t : ℝ) : nine.weight 2 0 t = GeometryRadial.Nine0.L1 (GeometryRadial.arg t) := by
  rw [T20.Spoke.Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([9096285802366, -26822821077369, 41678445989390, -32055955268782, 17440914359096, -6051030411096, 193182427882]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Nine0.L1] <;> ring
theorem weight01 (t : ℝ) : nine.weight 0 2 t = GeometryRadial.Nine0.L2 (GeometryRadial.arg t) := by
  rw [T20.Spoke.Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-1829676923757, 1793811130348, 3348018148341, 4473828657855, 2352231011639, -229866050855, -433268495643]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Nine0.L2] <;> ring
theorem radial0 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (nine.rad 0).approx t-(nine.rad 0).loss ≤
      (1-(1+t)*(nine.weight 2 0 t+nine.weight 0 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad0H,rad0Err,weight00,weight01]
  convert GeometryRadial.Nine0_price ht using 1 <;> unfold coul <;> ring
theorem weight10 (t : ℝ) : nine.weight 2 1 t = GeometryRadial.Nine1.L1 (GeometryRadial.arg t) := by
  rw [T20.Spoke.Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-2462530197148, 160405729121, -1707310783043, 434589107152, -3189000678104, -1323401068142, -503154737696]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Nine1.L1] <;> ring
theorem weight11 (t : ℝ) : nine.weight 1 2 t = GeometryRadial.Nine1.L2 (GeometryRadial.arg t) := by
  rw [T20.Spoke.Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-1829676923757, 1793811130348, 3348018148341, 4473828657855, 2352231011639, -229866050855, -433268495643]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Nine1.L2] <;> ring
theorem radial1 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (nine.rad 1).approx t-(nine.rad 1).loss ≤
      (1-(1+t)*(nine.weight 2 1 t+nine.weight 1 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad1H,rad1Err,weight10,weight11]
  convert GeometryRadial.Nine1_price ht using 1 <;> unfold coul <;> ring
theorem weight20 (t : ℝ) : nine.weight 0 1 t = GeometryRadial.Nine2.L1 (GeometryRadial.arg t) := by
  rw [T20.Spoke.Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-227460724258, 5739615839, -33138382704, 823732160, -24997922657, -1704691067, -2037136392]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Nine2.L1] <;> ring
theorem weight21 (t : ℝ) : nine.weight 1 0 t = GeometryRadial.Nine2.L2 (GeometryRadial.arg t) := by
  rw [T20.Spoke.Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-227460724258, 5739615839, -33138382704, 823732160, -24997922657, -1704691067, -2037136392]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Nine2.L2] <;> ring
theorem radial2 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (nine.rad 2).approx t-(nine.rad 2).loss ≤
      (1-(1+t)*(nine.weight 0 1 t+nine.weight 1 0 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad2H,rad2Err,weight20,weight21]
  convert GeometryRadial.Nine2_price ht using 1 <;> unfold coul <;> ring
theorem inverse (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
  |nine.inv.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ nine.inv.loss := by
  rw [invH,invErr,abs_sub_comm]
  exact GeometryRadial.inverse_error ht

theorem radial (a b : Cl) (hn : ¬(a=2 ∧ b=2)) (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    (nine.rad (edge a b)).approx t-(nine.rad (edge a b)).loss ≤
      (1-(1+t)*(nine.weight a b t+nine.weight b a t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  fin_cases a <;> fin_cases b
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial0 ht
    rwa [add_comm (nine.weight 2 0 t)] at h
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial1 ht
    rwa [add_comm (nine.weight 2 1 t)] at h
  · exact radial0 ht
  · exact radial1 ht
  · exact (hn ⟨rfl,rfl⟩).elim
end NineCurves
end T20.Spoke
