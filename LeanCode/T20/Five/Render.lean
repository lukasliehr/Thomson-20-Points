import T20.GeometryDummyRender
import T20.Five.Data
import T20.V16.Signed
open Finset
open T20.Dummy (Q)
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Five.Render
open T20.Rank Rank.Fraction T20.Valence
open CAP.Bernstein
variable (D : Certificate) (x y z : ℝ)
def harmonic (k : ℕ) (t : Fraction) := (horner t (leg k).num).divBy (leg k).denominator
theorem harmonic_val (k : ℕ) (t : Fraction) : val x y z (harmonic k t)=(leg k).val (val x y z t) := by
  have hd : 0<(leg k).denominator :=
    let ⟨_,hg⟩ := Rank.Zonal.bank_valid ⟨(k+1)%25,Nat.mod_lt _ (by decide)⟩
    hg.1
  rw [harmonic,divBy_val _ _ _ _ hd,horner_val,Rank.Zonal.Formula.val]
def zone (a b : Cl) (t : Fraction) :=
  let zn := Valence.Render.zn D.data
  let trace (a : Cl) := total (fun m => total (fun r => zn a m r*zn a m r) 3) D.zonal
  total (fun m => total (fun r => zn a m r*zn b m r*harmonic m t) 3) D.zonal + (trace a+trace b).divBy 40
theorem v_zone (a b : Cl) (t : Fraction) : val x y z (zone D a b t) = D.zone a b (val x y z t) := by
  simp only [zone,Certificate.zone,total_val,add_val,mul_val,Valence.Render.v_zn,harmonic_val,
    divBy_val _ _ _ _ (by decide : 0<40),pow_two,Nat.cast_ofNat]
def angular (a b c : Cl) (u v w : Fraction) :=
  total (fun m => total (fun r => Valence.Render.amp D.data a b m r u*Valence.Render.amp D.data a c m r v) D.ranks *
    (recQ u v w m).1) D.orders
theorem v_angular (a b c : Cl) (u v w : Fraction) :
    val x y z (angular D a b c u v w) = D.angular a b c (val x y z u) (val x y z v) (val x y z w) := by
  simp only [angular,Valence.Render.amp,Certificate.angular,Valence.Data.amp,total_val,mul_val,
    Valence.Render.v_sc,Valence.Render.v_arg,(recQ_val _ _ _ _ _ _ _).1,sum_mul]
def upperNorm (p : List ℤ) :=
  (total (fun i => lit (p.getD i 0).natAbs * (cheb (Valence.Render.argPoly ((lit D.height).divBy 100000)) i).1) p.length).divBy (2^48)
theorem v_max (p : List ℤ) :
    val x y z (upperNorm D p) = D.extendedNorm p := by
  rw [upperNorm,divBy_val _ _ _ _ (by decide : 0<2^48),total_val,sum_div,Certificate.extendedNorm]
  apply sum_congr rfl
  intro i _
  simp only [mul_val,lit_val,(cheb_val _ _ _ _ _).1,Valence.Render.v_arg,divBy_val _ _ _ _ (by decide : 0<100000),
    Int.cast_abs,Int.natCast_natAbs,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,Certificate.h,Rank.Poly.cheb]
  ring
def normW (a b : Cl) := if b=2 then upperNorm D (D.data.directed a b) else Valence.Render.norm (D.data.directed a b)
theorem v_normW (a b : Cl) : val x y z (normW D a b)=D.absWeight a b := by
  by_cases e : b=2 <;> simp only [normW,Certificate.absWeight,e,if_true,if_false,v_max,Valence.Render.v_norm]
def force (a b c : Cl) (u v w : Fraction) := if a=2 ∨ c=2 then 0 else
  (w-u*v)*Valence.Render.sc (D.data.directed a b) (Valence.Render.argPoly u)*Valence.Render.approx D.data.inv v+
    Valence.Render.loss D.data.inv*normW D a b
theorem v_force (hf : Valence.Render.Fits D.data) (a b c : Cl) (u v w : Fraction) :
    val x y z (force D a b c u v w) = D.force a b c (val x y z u) (val x y z v) (val x y z w) := by
  by_cases h : a=2 ∨ c=2 <;> simp only [force,Certificate.force,h,if_pos,if_neg,if_true,if_false,
    zero_val,add_val,mul_val,sub_val,Valence.Render.v_sc,Valence.Render.v_arg,Valence.Render.v_loss,
    Valence.Render.v_approx _ _ _ _ hf.hi,v_normW,Valence.Data.weight]
def paired (a b c : Cl) (u v w : Fraction) := 2*angular D a b c u v w+force D a b c u v w+force D a c b v u w
theorem v_paired (hf : Valence.Render.Fits D.data) (a b c : Cl) (u v w : Fraction) :
    val x y z (paired D a b c u v w)= D.term a b c (val x y z u) (val x y z v) (val x y z w)+D.term a c b (val x y z v) (val x y z u) (val x y z w) := by
  have sym (u v w : ℝ) : D.angular a c b v u w = D.angular a b c u v w := by
    simp only [Certificate.angular, show ∀m,Q m v u w=Q m u v w from fun m => Separation.tangent_symm _ _ _ _,mul_comm]
  simp only [paired,Certificate.term,add_val,mul_val,two_val,v_angular,v_force D x y z hf,sym]
  ring
def basic (a b : Cl) (u : Fraction) :=
  (if a=2 ∨ b=2 then 0 else Valence.Render.approx (D.data.rad 2) u-Valence.Render.loss (D.data.rad 2))-
    angular D a b b u u 1-angular D b a a u u 1
theorem v_basic (hf : Valence.Render.Fits D.data) (a b : Cl) (u : Fraction) :
    val x y z (basic D a b u)=D.basic a b (val x y z u) := by
  by_cases h : a=2 ∨ b=2 <;> simp only [basic,Certificate.basic,h,if_true,if_false,zero_val,sub_val,
    Valence.Render.v_approx _ _ _ _ (hf.hr 2),Valence.Render.v_loss,v_angular,one_val]

def extra (a : Cl) (u : Fraction) := Valence.Render.extra D.data a (lit 100*u)
theorem v_extra (hf : Valence.Render.Fits D.data) (a : Cl) (u : Fraction) :
    val x y z (extra D a u)=D.extra a (val x y z u) := by
  rw [extra,Valence.Render.v_extra _ _ _ _ hf.hw,mul_val,lit_val,Certificate.extra]
  norm_num
def coef (b c : Cl) : Fraction :=
  (if c=0 then lit 19 else 0) - (lit 5 - if b=0 then 1 else 0)
theorem v_coef (b c : Cl) : val x y z (coef b c)=Certificate.coeff b c := by
  unfold coef Certificate.coeff
  split_ifs <;> norm_num [sub_val,lit_val,one_val,zero_val]
def share (a b c : Cl) (u : Fraction) :=
  if a=2 then (basic D a b u-zone D a b u-coef b c*extra D b u).divBy 19 else
  if c=2 then extra D 2 u+zone D 1 1 u-zone D a b u else
    (basic D a b u-extra D 2 u-zone D 1 1 u).divBy 18
theorem v_share (hf : Valence.Render.Fits D.data) (a b c : Cl) (u : Fraction) :
    val x y z (share D a b c u)=D.share a b c (val x y z u) := by
  simp only [share,Certificate.share]
  split_ifs <;> simp only [divBy_val _ _ _ _ (by decide : 0<18),divBy_val _ _ _ _ (by decide : 0<19),
    add_val,sub_val,mul_val,v_basic D x y z hf,v_zone,v_coef,v_extra D x y z hf,Nat.cast_ofNat]
def rat (r : ℚ) := (lit r.num).divBy r.den
theorem v_rat (r : ℚ) : val x y z (rat r)=(r:ℝ) := by rw [rat,divBy_val _ _ _ _ r.den_pos,lit_val,Rat.cast_def]
def constant (a b c : Cl) := rat (D.reward (cas a b c))
theorem v_constant (a b c : Cl) : val x y z (constant D a b c)=D.constant a b c := v_rat _ _ _ _
def side (a b : Cl) (i : Fin 3) :=
  let s := span (Valence.edge a b)
  (lit s.l + lit (width s) * var i).divBy 100000
theorem v_side (a b : Cl) (i : Fin 3) :
    val x y z (side a b i)=Five.arg (span (Valence.edge a b)) (![x,y,z] i) := by
  simp only [side,divBy_val _ _ _ _ (by decide : 0<100000),add_val,lit_val,mul_val,var_val,Nat.cast_ofNat,Five.arg]
def expr (a b c : Cl) :=
  let u := side a b 0
  let v := side a c 1
  let w := side b c 2
  share D a b c u+share D a c b v+share D b c a w -
    (paired D a b c u v w+paired D b a c u w v+paired D c a b v w u)-constant D a b c
theorem v_expr (hf : Valence.Render.Fits D.data) (a b c : Cl) :
    val x y z (expr D a b c)=D.slack a b c
    (Five.arg (span (Valence.edge a b)) x)
    (Five.arg (span (Valence.edge a c)) y)
    (Five.arg (span (Valence.edge b c)) z) := by
  simp only [expr,sub_val,add_val,v_share D x y z hf,v_paired D x y z hf,v_constant,
    v_side,show ∀ u v w : ℝ, (![u,v,w]:Fin 3→ℝ) 0=u from fun _ _ _ => rfl,
    show ∀ u v w : ℝ, (![u,v,w]:Fin 3→ℝ) 1=v from fun _ _ _ => rfl,
    show ∀ u v w : ℝ, (![u,v,w]:Fin 3→ℝ) 2=w from fun _ _ _ => rfl,Certificate.slack,Certificate.mixed]
  ring

def test (a b c : Cl) (W : ℕ) (P : Params) (p scale : ℕ) : Bool :=
  Dummy.Render.front W P p &&
    V16.Code.signedBind (expr D a b c) (Dummy.Wide.wide W P) (Dummy.Wide.table W P p) scale

theorem sound (hf : Valence.Render.Fits D.data) {a b c : Cl} {W : ℕ} {P : Params} {p sc neg : ℕ}
    (h : test D a b c W P p sc=true)
    (hc : Five.ConeOK P neg sc (span (Valence.edge a b)) (span (Valence.edge a c)) (span (Valence.edge b c)))
    (s : Five.Sign P p neg) : D.Checked a b c := by
  intro u v w hu hv hw h₁ h₂ h₃
  obtain ⟨hr,ha,hb,hc',hm⟩ := hc
  obtain ⟨hx,ex⟩ := Five.Span.param ha h₁
  obtain ⟨hy,ey⟩ := Five.Span.param hb h₂
  obtain ⟨hz,ez⟩ := Five.Span.param hc' h₃
  have hp := s _ _ _ hx hy hz (Five.negDet_le hr hm (by rw [ex,ey,ez];exact Bern.sphere_det hu hv hw))
  simp only [test,Dummy.Render.front,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  have lifted := V16.Code.signed_bind h.2
  let f := expr D a b c
  have e := lift_sound _ _ _ (a:=f) (c:=f.den/Nat.gcd f.den sc) (d:=sc/Nat.gcd f.den sc) lifted
    (hp.trans_eq (Dummy.Wide.evals h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 _ _ _).symm)
  simpa only [f,v_expr D _ _ _ hf,ex,ey,ez] using e
#print axioms sound
end T20.Five.Render
