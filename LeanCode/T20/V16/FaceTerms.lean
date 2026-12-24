import T20.V16.Charge
import T20.V16.Signed
namespace T20.V16.Code
open Rank Rank.Fraction GeometryC12Weights GeometryC12Radials
noncomputable section
set_option maxHeartbeats 3000000

def num (a b : ℕ) : Fraction := (lit a).divBy (b+1)
def powF (x : Fraction) : ℕ → Fraction
  | 0 => 1
  | m+1 => powF x m * x

variable (x y z : ℝ)
theorem num_val (a b : ℕ) : val x y z (num a b) = (a:ℝ)/(b+1) := by
  rw [num,divBy_val _ _ _ _ (Nat.succ_pos b),lit_val]
  push_cast
  rfl
theorem pow_val (v : Fraction) (m : ℕ) : val x y z (powF v m) = val x y z v ^ m := by
  induction m with
  | zero => rw [powF,one_val,pow_zero]
  | succ m ih => rw [powF,mul_val,ih,pow_succ]

def position (u : Fraction) := (num 389 499-u)*num 2500 1260
theorem position_val (u : Fraction) :
    val x y z (position u)=(0.778-val x y z u)/(0.778-0.2736) := by
  simp only [position,sub_val,mul_val,num_val]
  norm_num;ring

def area (t u v : Fraction) :=
  1+2*t*u*v-powF t 2-powF u 2-powF v 2-(num 318402 90798)*(1-t)*(1-u)*(1-v)

theorem area_val (t u v : Fraction) :
    val x y z (area t u v)=defect 0.798 (val x y z t) (val x y z u) (val x y z v) := by
  simp only [area,defect,sub_val,mul_val,add_val,num_val,one_val,two_val,pow_val]
  norm_num <;> ring

def weight (u v w : Fraction) :=
  let a := 2*u-num 53 49
  let b := 2*v-num 53 49
  let c := 2*w-num 53 49
  (num 229 562949953421311) + (num 515 281474976710655)*(powF a 2+powF b 2+powF c 2) + (num 12885 562949953421311)*(powF a 4+powF b 4+powF c 4) +
    (num 4511 562949953421311)*(powF (a-b) 4+powF (b-c) 4+powF (c-a) 4) +
    (num 2567011032531 281474976710655)*powF ((num 1167 499-u-v-w)*num 25 37) 4
theorem weight_val (u v w : Fraction) :
    val x y z (weight u v w)=faceWeight (val x y z u) (val x y z v) (val x y z w) := by
  simp only [weight,faceWeight,sub_val,mul_val,add_val,num_val,two_val,pow_val]
  norm_num <;> ring

def db0 (a : Fraction) := (num 1 35184372088831)*powF a 0+(num 77 562949953421311)*powF a 1+(num 87 140737488355327)*powF a 2+(num 1475 562949953421311)*powF a 3+(num 5711 562949953421311)*powF a 4+(num 18897 562949953421311)*powF a 5+(num 23463 281474976710655)*powF a 6+(num 39839 281474976710655)*powF a 7+(num 6305 35184372088831)*powF a 8+(num 13871 70368744177663)*powF a 9+(num 29013 140737488355327)*powF a 10+(num 119685 562949953421311)*powF a 11
theorem db0_val (a : Fraction) : val x y z (db0 a) = bank0 (val x y z a) := by
  simp only [db0,bank0,mul_val,add_val,num_val,pow_val]
  norm_num <;> ring
def db1 (a : Fraction) := (num 11 281474976710655)*powF a 0+(num 103 562949953421311)*powF a 1+(num 459 562949953421311)*powF a 2+(num 1927 562949953421311)*powF a 3+(num 1911 140737488355327)*powF a 4+(num 28749 562949953421311)*powF a 5+(num 104195 562949953421311)*powF a 6+(num 189853 281474976710655)*powF a 7+(num 191671 70368744177663)*powF a 8+(num 8836223 562949953421311)*powF a 9+(num 2951421865015 562949953421311)*powF a 10+(num 9874275607875 562949953421311)*powF a 11
theorem db1_val (a : Fraction) : val x y z (db1 a) = bank1 (val x y z a) := by
  simp only [db1,bank1,mul_val,add_val,num_val,pow_val]
  norm_num <;> ring
def db2 (a : Fraction) := (num 7 140737488355327)*powF a 0+(num 133 562949953421311)*powF a 1+(num 301 281474976710655)*powF a 2+(num 2577 562949953421311)*powF a 3+(num 10413 562949953421311)*powF a 4+(num 4963 70368744177663)*powF a 5+(num 143601 562949953421311)*powF a 6+(num 252339 281474976710655)*powF a 7+(num 463655 140737488355327)*powF a 8+(num 1112733 70368744177663)*powF a 9+(num 77548930375069 281474976710655)*powF a 10+(num 63464420993853 562949953421311)*powF a 11
theorem db2_val (a : Fraction) : val x y z (db2 a) = bank2 (val x y z a) := by
  simp only [db2,bank2,mul_val,add_val,num_val,pow_val]
  norm_num <;> ring

private theorem series_as_direct (v : List ℤ) (t : ℝ) : Curves.seriesR v t=Valence.direct t 0 v := by
  simp [Curves.seriesR,Valence.direct_sum]

private theorem same_T (z : ℝ) (m : ℕ) : CAP.Wsos.tV z m=T z m := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h g => rw [CAP.Wsos.tV,T,h,g]

theorem norm_true (a : Input) (ha : a.e=true) :
    (a.point x y z).normArg = V16.normArg (a.point x y z).t := by
  have e : (a.point x y z).e=true := ha
  rw [Side.normArg,e,if_pos rfl]
  unfold V16.normArg
  norm_num <;> ring

def ap1 (s : Input) := series [614642316678925, 178916326133361, 38782583765409, 9323963061027, 2352011597535, 610035247547, 161119733131, 43101224630, 11639879222, 3166546275, 866464917, 238217990, 65751683, 18208762, 5056919, 1407851, 392788, 109794, 30742, 8621, 2422, 681, 193, 54, 17, 4] s 49
theorem ap1_val (s : Input) (h : s.e=true) :
    val x y z (ap1 s)=approx1 (V16.normArg (s.point x y z).t) := by
  rw [ap1,series_val,norm_true x y z s h]
  simp only [series_as_direct]
  norm_num [Valence.direct,same_T,approx1] <;> ring

def ap3 (s : Input) := series [833748926719108, 698196532202526, 248653078391740, 83088145756703, 26830007946999, 8480323471680, 2641457290885, 814039579648, 248843711132, 75585703520, 22841201413, 6873180313, 2060885102, 616081174, 183693102, 54646893, 16224669, 4808651, 1422955, 420484, 124098, 36583, 10775, 3169, 928, 252] s 49
theorem ap3_val (s : Input) (h : s.e=true) :
    val x y z (ap3 s)=approx3 (V16.normArg (s.point x y z).t) := by
  rw [ap3,series_val,norm_true x y z s h]
  simp only [series_as_direct]
  norm_num [Valence.direct,same_T,approx3] <;> ring

def ap5 (s : Input) := series [1316845968209408, 1646105430335820, 788075937998180, 331523995539413, 129169151664292, 47833718542332, 17084516828443, 5939074753503, 2021664442669, 676717658455, 223432003636, 72932265554, 23577434663, 7559225059, 2406260311, 761172153, 239452523, 74958314, 23361965, 7252363, 2243337, 691663, 212610, 65136, 19768, 5524] s 49
theorem ap5_val (s : Input) (h : s.e=true) :
    val x y z (ap5 s)=approx5 (V16.normArg (s.point x y z).t) := by
  rw [ap5,series_val,norm_true x y z s h]
  simp only [series_as_direct]
  norm_num [Valence.direct,same_T,approx5] <;> ring

def ap7 (s : Input) := series [2322302428687286, 3511600535914410, 2033811153431953, 1011756164786160, 456377391943867, 192284940904843, 77045761949158, 29704289087777, 11108373726276, 4052718046761, 1448645056808, 508990788452, 176234396854, 60252936026, 20374086366, 6822889507, 2265311950, 746378256, 244231365, 79422942, 25682808, 8262379, 2645410, 842684, 265238, 76361] s 49
theorem ap7_val (s : Input) (h : s.e=true) :
    val x y z (ap7 s)=approx7 (V16.normArg (s.point x y z).t) := by
  rw [ap7,series_val,norm_true x y z s h]
  simp only [series_as_direct]
  norm_num [Valence.direct,same_T,approx7] <;> ring

#print axioms ap7_val
end
end T20.V16.Code
