import T20.V16.FaceTerms
import T20.V16.Physical
namespace T20.V16.Code
open Rank Rank.Fraction GeometryC12Weights GeometryC12Radials
noncomputable section
set_option maxHeartbeats 2200000

def costError (m : ℕ) (e : Fraction) :=
  let d := e*powF (num 5 3) m
  d*(2+d)
def tiltBound (t u v : Input) :=
  let r := position t.T
  let a := 1+t.T-u.T-v.T
  let e := num 56295 562949953421311
  let f := num 25543 140737488355327
  let p := powF a 1*ap1 u*ap1 v + costError 1 e
  let q := powF a 3*ap3 u*ap3 v - costError 3 e
  let s := powF a 5*ap5 u*ap5 v + costError 5 e
  let w := powF a 7*ap7 u*ap7 v - costError 7 f
  db0 r*p + (db1 r+db2 r*(1-r))*(p-q+num 3 4*s-num 1 6*w)
def faceBound (a b c : Input) :=
  area a.T b.T c.T * weight a.T b.T c.T + tiltBound a b c + tiltBound b a c + tiltBound c a b
def target := expr dataH mh true true true - faceBound ⟨true,0⟩ ⟨true,1⟩ ⟨true,2⟩

variable (x y z : ℝ)
theorem costError_val (m : ℕ) (e : Fraction) :
    val x y z (costError m e) = lossPower m (val x y z e) := by
  simp only [costError,mul_val,pow_val,num_val,add_val,two_val,lossPower]
  norm_num

theorem tiltBound_val (t u v : Input) (hu : u.e=true) (hv : v.e=true) :
    val x y z (tiltBound t u v) =
    T20.V16.charge (t.point x y z).t (u.point x y z).t (v.point x y z).t := by
  simp only [tiltBound,T20.V16.charge,approxPower,mul_val,db0_val,db1_val,db2_val,position_val,sub_val,
    add_val,num_val,t_val,pow_val,one_val,costError_val,
    ap1_val _ _ _ u hu,ap3_val _ _ _ u hu,ap5_val _ _ _ u hu,ap7_val _ _ _ u hu,
    ap1_val _ _ _ v hv,ap3_val _ _ _ v hv,ap5_val _ _ _ v hv,ap7_val _ _ _ v hv]
  norm_num

theorem faceBound_val (a b c : Input) (ha : a.e=true) (hb : b.e=true) (hc : c.e=true) :
    val x y z (faceBound a b c)=fullCharge (a.point x y z).t (b.point x y z).t (c.point x y z).t := by
  simp only [faceBound,fullCharge,add_val,mul_val,area_val,weight_val,t_val,
    tiltBound_val _ _ _ a b c hb hc,tiltBound_val _ _ _ b a c ha hc,tiltBound_val _ _ _ c a b ha hb]

theorem target_val :
    val x y z target = dataH.slack (chart true x) (chart true y) (chart true z) -
      fullCharge (arg (span true) x) (arg (span true) y) (arg (span true) z) := by
  rw [target,sub_val,expr,slack_val _ _ _ _ _ _ _ _ chartH bh,faceBound_val _ _ _ _ _ _ rfl rfl rfl]
  rfl

open CAP.Bernstein
theorem face_of_cert {P : Params} {X Y d : ℕ}
    (hc : ConeOK P Y d (span true) (span true) (span true)) (hs : Sign P X Y)
    (heat : bindOK target P X d=true) : FaceEstimate := by
  intro a b c h1 h2 h3 hd
  obtain ⟨h0,wa,wb,wc,hok⟩ := hc
  obtain ⟨hx,ex⟩ := Span.param wa h1
  obtain ⟨hy,ey⟩ := Span.param wb h2
  obtain ⟨hz,ez⟩ := Span.param wc h3
  have hp := hs _ _ _ hx hy hz (negDet_le h0 hok (by rw [ex,ey,ez];exact hd))
  have e := lift_sound _ _ _ (a:=target) (c:=target.den/Nat.gcd target.den d) (d:=d/Nat.gcd target.den d) heat hp
  rw [target_val] at e
  simpa only [chart,ex,ey,ez] using sub_nonneg.mp e
#print axioms face_of_cert
end
end T20.V16.Code
