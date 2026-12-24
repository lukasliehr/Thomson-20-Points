import T20.GeometryDummyDual
import T20.GeometryValCompact
open Finset
noncomputable section
namespace T20.Dummy.Wide
open CAP CAP.Bernstein
def wide (W : ℕ) (P : Params) := {P with V := W}

def table (W : ℕ) (P : Params) (p : ℕ) := Bern.repack P.V W 16 (cube P.n) p

theorem evals {W : ℕ} {P : Params} {p : ℕ} (hP : 1 ≤ P.V) (hw : P.aH < W)
    (hm : cube P.n ≤ 2^16) (hp : dataOk P p = true) (x y z : ℝ) :
    pEval (wide W P) (table W P p) x y z = pEval P p x y z := by
  have he := (data_rep P p hP hp).1.1
  have hk := (data_rep P p hP hp).1.2
  have htab : table W P p = packSum W (cube P.n) (slot P.V p) := by
    exact (congrArg (Bern.repack P.V W 16 (cube P.n)) he).trans
      (Bern.repack_spec P.V W 16 (cube P.n) (slot P.V p) hm (fun _ _ => slot_lt _ _ _))
  have hslot (i : ℕ) (hi : i < cube P.n) : slot W (table W P p) i = slot P.V p i := by
    rw [htab]
    exact slot_packSum W (cube P.n) (slot P.V p) (fun u hu => (hk u hu).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hw)) i hi
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun i hi => ?_
  have hijk : i + (P.n + 1) * (j + (P.n + 1) * k) < cube P.n := by
    simpa only [cube, Nat.mul_eq, Nat.succ_eq_add_one, mul_assoc] using
      digit_lt (Finset.mem_range.mp hi) (digit_lt (Finset.mem_range.mp hj) (Finset.mem_range.mp hk))
  simp only [coef, wide, hslot _ hijk]

end T20.Dummy.Wide
namespace T20.Dummy.Render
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
  (total (fun i => lit (p.getD i 0).natAbs * (cheb (Valence.Render.argPoly ((lit D.height).divBy 1000)) i).1) p.length).divBy (2^48)
theorem v_max (p : List ℤ) :
    val x y z (upperNorm D p) = D.extendedNorm p := by
  rw [upperNorm,divBy_val _ _ _ _ (by decide : 0<2^48),total_val,sum_div,Certificate.extendedNorm]
  apply sum_congr rfl
  intro i _
  simp only [mul_val,lit_val,(cheb_val _ _ _ _ _).1,Valence.Render.v_arg,divBy_val _ _ _ _ (by decide : 0<1000),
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
def share (a b c : Cl) (u : Fraction) := if a=2 then (basic D a b u-zone D a b u).divBy 19 else
  if c=2 then Valence.Render.extra D.data 2 u else
    (basic D a b u-Valence.Render.extra D.data 2 u-zone D 1 1 u).divBy 18
theorem v_share (hf : Valence.Render.Fits D.data) (a b c : Cl) (u : Fraction) :
    val x y z (share D a b c u)=D.share a b c (val x y z u) := by
  by_cases hv : a=2 <;> by_cases hw : c=2 <;> simp only [share,Certificate.share,hv,hw,if_true,if_false,
    divBy_val _ _ _ _ (by decide : 0<18),divBy_val _ _ _ _ (by decide : 0<19),sub_val,v_basic D x y z hf,v_zone,
    Valence.Render.v_extra _ _ _ _ hf.hw,Nat.cast_ofNat]
def rat (r : ℚ) := (lit r.num).divBy r.den
theorem v_rat (r : ℚ) : val x y z (rat r)=(r:ℝ) := by rw [rat,divBy_val _ _ _ _ r.den_pos,lit_val,Rat.cast_def]
def constant (a : Cl) := if a=2 then rat D.poleConstant else rat D.freeConstant
theorem v_constant (a : Cl) : val x y z (constant D a)=D.constant a := by by_cases he:a=2 <;> simp [constant,Certificate.constant,he,v_rat]
def expr (a b c : Cl) :=
  let u := Valence.Render.side D.data a b 0
  let v := Valence.Render.side D.data a c 1
  let w := Valence.Render.side D.data b c 2
  share D a b c u+share D a c b v+share D b c a w -
    (paired D a b c u v w+paired D b a c u w v+paired D c a b v w u)-constant D a
theorem v_expr (hf : Valence.Render.Fits D.data) (a b c : Cl) :
    val x y z (expr D a b c)=D.slack a b c
    (Bern.arg (D.data.spans (Valence.edge a b)) x)
    (Bern.arg (D.data.spans (Valence.edge a c)) y)
    (Bern.arg (D.data.spans (Valence.edge b c)) z) := by
  simp only [expr,sub_val,add_val,v_share D x y z hf,v_paired D x y z hf,v_constant,
    Valence.Render.v_side,show ∀ u v w : ℝ, (![u,v,w]:Fin 3→ℝ) 0=u from fun _ _ _ => rfl,
    show ∀ u v w : ℝ, (![u,v,w]:Fin 3→ℝ) 1=v from fun _ _ _ => rfl,
    show ∀ u v w : ℝ, (![u,v,w]:Fin 3→ℝ) 2=w from fun _ _ _ => rfl,Certificate.slack,Certificate.mixed]
  ring
def front (W : ℕ) (P : Params) (p : ℕ) : Bool :=
  Nat.ble 1 P.V && Nat.blt P.aH W && Nat.ble (cube P.n) (2^16) && dataOk P p
def test (a b c : Cl) (W : ℕ) (P : Params) (p scale : ℕ) : Bool :=
  let f := expr D a b c
  let g := Nat.gcd f.den scale
  front W P p && f.liftOk (Wide.wide W P) (Wide.table W P p) (f.den/g) (scale/g)
theorem sound (hf : Valence.Render.Fits D.data) {a b c : Cl} {W : ℕ} {P : Params} {p sc : ℕ}
    (h : test D a b c W P p sc=true)
    (hg : Bern.SphereValid P p (D.data.spans (Valence.edge a b)) (D.data.spans (Valence.edge a c)) (D.data.spans (Valence.edge b c))) : D.Checked a b c := by
  intro u v w hu hv hw h₁ h₂ h₃
  simp only [test,front,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  have hh := lift_sound _ _ _ h.2 ((hg u v w hu hv hw h₁ h₂ h₃).trans_eq
    (Wide.evals h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 _ _ _).symm)
  simpa only [v_expr D _ _ _ hf,(Bern.Span.param (hf.hw _) h₁).2,(Bern.Span.param (hf.hw _) h₂).2,
    (Bern.Span.param (hf.hw _) h₃).2] using hh
end T20.Dummy.Render
