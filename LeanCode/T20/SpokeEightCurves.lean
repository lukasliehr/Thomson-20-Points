import T20.SpokePrices
import T20.SpokeEight
noncomputable section
namespace T20.Spoke
open T20.Separation T20.Curves T20.Valence
namespace EightCurves
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
theorem invH (t : ℝ) : eight.inv.approx t = GeometryRadial.Inverse0.H (GeometryRadial.arg t) := by
  have coords : eight.inv.arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show eight.inv.lo=0 by rfl,show eight.inv.hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([224727752076991, 306802769793664, 185302226529127, 106197179474353, 59096747145428, 32270632216464, 17391120799295, 9281639070218, 4916728592163, 2589135631362, 1356885202772, 708270991950, 368465770061, 191139035276, 98906663580, 51069523738, 26318849127, 13540038594, 6954155681, 3564481526, 1820211018, 919420329, 446123201, 180827557]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Inverse0.H] <;> ring
theorem invErr : eight.inv.loss = (441782067/281474976710656) := by change (441782067:ℝ)/2^48 = _; norm_num
theorem rad0H (t : ℝ) : (eight.rad 0).approx t = GeometryRadial.Eight0.H (GeometryRadial.arg t) := by
  have coords : (eight.rad 0).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (eight.rad 0).lo=0 by rfl,show (eight.rad 0).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([234258247754055, 151887517160373, 70999919932571, 2391079990628, 9447163259750, 20800577584987, -5844338196658, 866070134785, 4717162170842, -2429531001175, 800924939841, 171387475868, 64656174885, 27682684245, 12453755289, 5745760612, 2691141832, 1273089725, 606541512, 290494577, 139649509, 67235537, 32206963, 14942862, 5869465]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Eight0.H] <;> ring
theorem rad0Err : (eight.rad 0).loss = (1570209/35184372088832) := by change (12561672:ℝ)/2^48 = _; norm_num
theorem rad1H (t : ℝ) : (eight.rad 1).approx t = GeometryRadial.Eight1.H (GeometryRadial.arg t) := by
  have coords : (eight.rad 1).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (eight.rad 1).lo=0 by rfl,show (eight.rad 1).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([234658626840949, 121950382295403, 32995955315577, 1826040871830, -7245911919519, -8031797210483, -7139747723584, -5828666036256, -4366737469704, -2563169676671, -1100220385988, -409344924427, -174447157755, -77621571255, -35359383220, -16354423148, -7646305833, -3603995035, -1709444264, -814879376, -389912302, -186887737, -89152640, -41217052, -16149117]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Eight1.H] <;> ring
theorem rad1Err : (eight.rad 1).loss = (34172255/281474976710656) := by change (34172255:ℝ)/2^48 = _; norm_num
theorem rad2H (t : ℝ) : (eight.rad 2).approx t = GeometryRadial.Eight2.H (GeometryRadial.arg t) := by
  have coords : (eight.rad 2).arg t=GeometryRadial.arg t := by
    rw [Curve.arg,show (eight.rad 2).lo=0 by rfl,show (eight.rad 2).hi=1778 by rfl]
    norm_num [GeometryRadial.arg] <;> ring
  rw [approx_direct,coords]
  change direct (GeometryRadial.arg t) 0 ([242210934534160, 138468076564084, 52105182964391, 21533780746317, 9265311703764, 4285062411336, 2188976257360, 1115147852228, 543099772781, 268698155370, 135289378643, 59298341957, 27601806499, 13053451867, 6225248470, 2985341849, 1437480115, 694376223, 336286090, 163202009, 79315274, 38535780, 18599305, 8681273, 3423734]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Eight2.H] <;> ring
theorem rad2Err : (eight.rad 2).loss = (7440385/281474976710656) := by change (7440385:ℝ)/2^48 = _; norm_num
theorem weight00 (t : ℝ) : eight.weight 2 0 t = GeometryRadial.Eight0.L1 (GeometryRadial.arg t) := by
  rw [T20.Spoke.Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([52370703085036, -69517364850635, -91745210280881, 111704960355245, 16975630948039, -149382815086207, 164782073839306, -102054529020989, 38013740567171, -7716797541991]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Eight0.L1] <;> ring
theorem weight01 (t : ℝ) : eight.weight 0 2 t = GeometryRadial.Eight0.L2 (GeometryRadial.arg t) := by
  rw [T20.Spoke.Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-14950624855752, -144310970604, 1275110641042, 2052465956650, 113290123313, -30425939366, -2214165080304, 145447621377, 729476215970, 305579289310]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Eight0.L2] <;> ring
theorem radial0 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (eight.rad 0).approx t-(eight.rad 0).loss ≤
      (1-(1+t)*(eight.weight 2 0 t+eight.weight 0 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad0H,rad0Err,weight00,weight01]
  convert GeometryRadial.Eight0_price ht using 1 <;> unfold coul <;> ring
theorem weight10 (t : ℝ) : eight.weight 2 1 t = GeometryRadial.Eight1.L1 (GeometryRadial.arg t) := by
  rw [T20.Spoke.Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-14392528998552, 10942089581346, 9602394171202, 20793756820214, 10597968197505, 9312971536019, 7815436776082, 4619726504216, 3139673504044, 1252265556892]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Eight1.L1] <;> ring
theorem weight11 (t : ℝ) : eight.weight 1 2 t = GeometryRadial.Eight1.L2 (GeometryRadial.arg t) := by
  rw [T20.Spoke.Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-14950624855752, -144310970604, 1275110641042, 2052465956650, 113290123313, -30425939366, -2214165080304, 145447621377, 729476215970, 305579289310]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Eight1.L2] <;> ring
theorem radial1 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (eight.rad 1).approx t-(eight.rad 1).loss ≤
      (1-(1+t)*(eight.weight 2 1 t+eight.weight 1 2 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad1H,rad1Err,weight10,weight11]
  convert GeometryRadial.Eight1_price ht using 1 <;> unfold coul <;> ring
theorem weight20 (t : ℝ) : eight.weight 0 1 t = GeometryRadial.Eight2.L1 (GeometryRadial.arg t) := by
  rw [T20.Spoke.Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-15538252464267, -2720759761024, -206563512237, -161307917841, 451205559654, -186952644346, -127523660106, -149750643602, 24584690466, -50922989932]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Eight2.L1] <;> ring
theorem weight21 (t : ℝ) : eight.weight 1 0 t = GeometryRadial.Eight2.L2 (GeometryRadial.arg t) := by
  rw [T20.Spoke.Data.weight,scaled_direct,arg_eq]
  change direct (GeometryRadial.arg t) 0 ([-15538252464267, -2720759761024, -206563512237, -161307917841, 451205559654, -186952644346, -127523660106, -149750643602, 24584690466, -50922989932]:List ℤ)/(2:ℝ)^48 = _
  norm_num [direct,GeometryRadial.Eight2.L2] <;> ring
theorem radial2 {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 0.778) :
      (eight.rad 2).approx t-(eight.rad 2).loss ≤
      (1-(1+t)*(eight.weight 0 1 t+eight.weight 1 0 t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  rw [rad2H,rad2Err,weight20,weight21]
  convert GeometryRadial.Eight2_price ht using 1 <;> unfold coul <;> ring
theorem inverse (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
  |eight.inv.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ eight.inv.loss := by
  rw [invH,invErr,abs_sub_comm]
  exact GeometryRadial.inverse_error ht

theorem radial (a b : Cl) (hn : ¬(a=2 ∧ b=2)) (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 0.778) :
    (eight.rad (edge a b)).approx t-(eight.rad (edge a b)).loss ≤
      (1-(1+t)*(eight.weight a b t+eight.weight b a t)/2)*(Real.sqrt (2-2*t))⁻¹ := by
  fin_cases a <;> fin_cases b
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial0 ht
    rwa [add_comm (eight.weight 2 0 t)] at h
  · exact radial2 ht
  · exact radial2 ht
  · have h := radial1 ht
    rwa [add_comm (eight.weight 2 1 t)] at h
  · exact radial0 ht
  · exact radial1 ht
  · exact (hn ⟨rfl,rfl⟩).elim
end EightCurves
end T20.Spoke
