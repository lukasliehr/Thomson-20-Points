import T20.GeometryValCompact
import T20.SpokeCone
import T20.SpokeValence
noncomputable section
namespace T20.Spoke.Render
open Valence Inner Rank Rank.Fraction Curves Finset Separation
variable (x y z : ℝ) (D : T20.Spoke.Data)
def harm (k : Fin 20) (t : Fraction) : Fraction :=
  (horner t (Zonal.wheelLeg k).num).divBy (Zonal.wheelLeg k).denominator
theorem harm_val (k : Fin 20) (t : Fraction) :
    val x y z (harm k t) = (Zonal.wheelLeg k).val (val x y z t) := by
  have h : 0 < (Zonal.wheelLeg k).denominator := by
    obtain ⟨_,ok⟩ := Zonal.bank_valid ⟨k.val+1,by have := k.isLt; omega⟩
    exact ok.1
  rw [harm,divBy_val _ _ _ _ h,horner_val,Zonal.Formula.val]
def sum (n : ℕ) [NeZero n] (f : Fin n → Fraction) :=
  total (fun i => f (Fin.ofNat n i)) n

theorem v_sum (n : ℕ) [NeZero n] (f : Fin n → Fraction) :
    val x y z (sum n f) = ∑ i, val x y z (f i) := by
  simp [sum, total_val, Fin.ofNat, Nat.mod_eq_of_lt]

theorem v_cheb (u : ℝ) (n : ℕ) : Poly.cheb u n = CAP.Wsos.tV u n := rfl

def poly (p : dirList) (u : Fraction) :=
  total (fun i => lit (p.getD i 0) * (Fraction.cheb u i).1) p.length

theorem v_poly (p : dirList) (u : Fraction) :
    val x y z (poly p u) = seriesR p (val x y z u) := by
  simp only [poly, total_val, mul_val, lit_val, (cheb_val _ _ _ _ _).1, v_cheb, seriesR]

def sc (p : dirList) (u : Fraction) := (poly p u).divBy (2^48)

theorem v_sc (p : dirList) (u : Fraction) :
    val x y z (sc p u) = scaled p (val x y z u) := by
  rw [sc, divBy_val _ _ _ _ (by decide : 0 < 2^48), v_poly, Nat.cast_pow, Nat.cast_ofNat, scaled]

def norm (p : dirList) :=
  (total (fun i => lit (p.getD i 0).natAbs) p.length).divBy (2^48)

theorem v_norm (p : dirList) : val x y z (norm p) = norm1 p := by
  rw [norm, divBy_val _ _ _ _ (by decide : 0 < 2^48), total_val, sum_div, norm1]
  simp only [lit_val, Nat.cast_pow, Nat.cast_ofNat, Int.cast_abs, Int.natCast_natAbs]

def times1000 (u : Fraction) : Fraction :=
  if u.den ∣ 1000 then ⟨.lit (1000 / u.den)*u.num, 1, Nat.one_pos⟩ else lit 1000 * u

theorem v_times1000 (u : Fraction) : val x y z (times1000 u) = 1000 * val x y z u := by
  by_cases h : u.den ∣ 1000
  · have he : ((1000/u.den : ℕ) : ℝ) = 1000 / u.den :=
      (eq_div_iff (Nat.cast_ne_zero.mpr u.pos.ne')).mpr (by exact_mod_cast Nat.div_mul_cancel h)
    simp only [times1000, if_pos h, Fraction.val, Separation.Poly.Expr.v_mul,
      Separation.Poly.Expr.v_lit, he, Nat.cast_one, div_one]
    ring
  · simp [times1000, h, mul_val, lit_val]

def argPoly (u : Fraction) := (times1000 u + lit 111).divBy 889

theorem v_arg (u : Fraction) : val x y z (argPoly u) = arg (val x y z u) := by
  simp only [argPoly, divBy_val _ _ _ _ (by decide : 0 < 889), add_val, v_times1000,
    lit_val, arg, Int.cast_ofNat, Nat.cast_ofNat]

def approx (q : Curve) (u : Fraction) :=
  (poly q.terms ((2 * (lit 1000 + times1000 u) - lit q.lo - lit q.hi).divBy (q.hi-q.lo))).divBy (2^q.prec)

def loss (q : Curve) := (lit q.err).divBy (2^q.prec)

theorem v_approx (q : Curve) (hq : q.lo < q.hi) (u : Fraction) :
    val x y z (approx q u) = q.approx (val x y z u) := by
  simp only [approx, divBy_val _ _ _ _ (Nat.two_pow_pos _), v_poly,
    divBy_val _ _ _ _ (Nat.sub_pos_of_lt hq), sub_val, mul_val, add_val, lit_val,
    two_val, v_times1000, Curve.approx, Curve.arg, Nat.cast_pow, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_natCast]
  rw [show 2 * (1000 + 1000 * val x y z u) = 2000 * (1 + val x y z u) by ring]

theorem v_loss (q : Curve) : val x y z (loss q) = q.loss := by
  simp only [loss, divBy_val _ _ _ _ (Nat.two_pow_pos _), lit_val,
    Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast, Curve.loss]

def zn (a : Cl) (m r : ℕ) := (lit (D.zraw a m r)).divBy (2^48)

theorem v_zn (a : Cl) (m r : ℕ) : val x y z (zn D a m r) = D.zcol a m r := by
  rw [zn, divBy_val _ _ _ _ (by decide : 0<2^48), lit_val, Nat.cast_pow, Nat.cast_ofNat, T20.Spoke.Data.zcol]

def zval (a b : Cl) (t : Fraction) :=
  sum 20 fun m => sum 3 fun r => zn D a m r * zn D b m r * harm m t

def trace (a : Cl) :=
  sum 20 fun m => sum 3 fun r => zn D a m r * zn D a m r

def zone (a b : Cl) (t : Fraction) :=
  zval D a b t + (trace D a + trace D b).divBy 38

theorem v_zone (a b : Cl) (t : Fraction) :
    val x y z (zone D a b t) = D.zone a b (val x y z t) := by
  simp only [zone, zval, trace, v_sum, add_val, mul_val, harm_val,
    divBy_val _ _ _ _ (by decide : 0 < 38), v_zn, T20.Spoke.Data.zone, T20.Spoke.Data.trace, T20.Spoke.Data.zval, pow_two,
    Nat.cast_ofNat]

def amp (a b : Cl) (m r : ℕ) (u : Fraction) :=
  sc (D.column a b m r) (argPoly u)

def angular (a b c : Cl) (u v w : Fraction) :=
  total (fun m => total (fun r => amp D a b m r u * amp D a c m r v) 15 *
    (recQ u v w m).1) 13

theorem v_angular (a b c : Cl) (u v w : Fraction) :
    val x y z (angular D a b c u v w) = D.angular a b c (val x y z u) (val x y z v) (val x y z w) := by
  simp only [angular, amp, total_val, mul_val, v_sc, v_arg, (recQ_val _ _ _ _ _ _ _).1,
    T20.Spoke.Data.angular, T20.Spoke.Data.amp, sum_mul]

def force (a b : Cl) (u v w : Fraction) :=
  (w-u*v) * sc (D.directed a b) (argPoly u) * approx D.inv v + loss D.inv * norm (D.directed a b)

def term (a b c : Cl) (u v w : Fraction) :=
  angular D a b c u v w + force D a b u v w

theorem v_term (hw : D.inv.lo < D.inv.hi) (a b c : Cl) (u v w : Fraction) :
    val x y z (term D a b c u v w) = D.term a b c (val x y z u) (val x y z v) (val x y z w) := by
  simp only [term, force, add_val, mul_val, sub_val, v_sc, v_arg, v_approx _ _ _ _ hw, v_norm,
    v_angular, v_loss, T20.Spoke.Data.term, T20.Spoke.Data.force, T20.Spoke.Data.weight]

def mixed (a b c : Cl) (u v w : Fraction) :=
  term D a b c u v w + term D a c b v u w + term D b a c u w v +
  term D b c a w u v + term D c a b v w u + term D c b a w v u

theorem v_mixed (hw : D.inv.lo < D.inv.hi) (a b c : Cl) (u v w : Fraction) :
    val x y z (mixed D a b c u v w) = D.mixed a b c (val x y z u) (val x y z v) (val x y z w) := by
  simp only [mixed, T20.Spoke.Data.mixed, add_val, v_term x y z D hw]

def basic (a b : Cl) (u : Fraction) :=
  approx (D.rad (edge a b)) u - loss (D.rad (edge a b)) -
  angular D a b b u u 1 - angular D b a a u u 1

theorem v_basic (hw : ∀ e, (D.rad e).lo < (D.rad e).hi) (a b : Cl) (u : Fraction) :
    val x y z (basic D a b u) = D.basic a b (val x y z u) := by
  simp only [basic, T20.Spoke.Data.basic, sub_val, v_approx _ _ _ _ (hw _), v_loss, v_angular, one_val]

def extra (a : Cl) (u : Fraction) :=
  let b := D.spans a
  sc (D.transfer a) (2 * (times1000 (lit 10*u) - lit b.l).divBy (Bern.width b).toNat - 1)

theorem v_extra (hw : ∀ e, 0 < Bern.width (D.spans e)) (a : Cl) (u : Fraction) :
    val x y z (extra D a u) = D.extra a (val x y z u) := by
  rw [extra, v_sc, sub_val, one_val, mul_val, two_val,
    divBy_val _ _ _ _ (show 0 < (Bern.width (D.spans a)).toNat by have := hw a; omega), sub_val, v_times1000, lit_val,
    T20.Spoke.Data.extra, Bern.Span.coord, mul_val, lit_val,Int.cast_ofNat]
  rw [show ((Bern.width (D.spans a)).toNat:ℝ) = Bern.width (D.spans a) by
      exact_mod_cast Int.toNat_of_nonneg (hw a).le]

def qty (b c : Cl) : Fraction :=
  (if c = 0 then lit 18 else 0) - (lit D.d - if b = 0 then 1 else 0)

theorem v_qty (b c : Cl) :
    val x y z (qty D b c) = D.coeff b c := by
  simp only [qty, T20.Spoke.Data.coeff, sub_val, apply_ite (val x y z),
    lit_val, zero_val, one_val, Int.cast_ofNat, Int.cast_natCast]

def share (a b c : Cl) (u : Fraction) :=
  if a = 2 then (basic D a b u - zone D a b u - qty D b c * extra D b u).divBy 18
  else if c = 2 then extra D 2 u + zone D 1 1 u - zone D a b u
  else (basic D a b u - extra D 2 u - zone D 1 1 u).divBy 17

theorem v_share (hw : ∀ e, 0 < Bern.width (D.spans e)) (hr : ∀ e, (D.rad e).lo < (D.rad e).hi)
    (a b c : Cl) (u : Fraction) :
    val x y z (share D a b c u) = D.share a b c (val x y z u) := by
  simp only [share, T20.Spoke.Data.share, apply_ite (val x y z), divBy_val _ _ _ _ (by decide : 0 < 18),
    divBy_val _ _ _ _ (by decide : 0 < 17), Nat.cast_ofNat, add_val, sub_val, mul_val,
    v_basic _ _ _ _ hr, v_zone, v_qty, v_extra _ _ _ _ hw]

def constant (a b c : Cl) := (lit (D.c (cas a b c))).divBy (2^48)

structure Fits : Prop where
  hw : ∀ e, 0 < Bern.width (D.spans e)
  hr : ∀ e, (D.rad e).lo < (D.rad e).hi
  hi : D.inv.lo < D.inv.hi

theorem q_symm (u v w : ℝ) (k : ℕ) : Q k u v w = Q k v u w :=
  Separation.tangent_symm u v w k

theorem angular_sym (a b c : Cl) (u v w : ℝ) :
    D.angular a c b v u w = D.angular a b c u v w := by
  simp only [T20.Spoke.Data.angular, q_symm v u w, mul_comm]

def both (a b c : Cl) (u v w : Fraction) :=
  2 * angular D a b c u v w + force D a b u v w + force D a c v u w

theorem both_val (h : Fits D) (a b c : Cl) (u v w : Fraction) :
    val x y z (both D a b c u v w) =
      D.term a b c (val x y z u) (val x y z v) (val x y z w) +
      D.term a c b (val x y z v) (val x y z u) (val x y z w) := by
  simp only [both, force, add_val, mul_val, sub_val, two_val, v_sc, v_arg, v_approx _ _ _ _ h.hi,
    v_norm, v_angular, v_loss, T20.Spoke.Data.term, T20.Spoke.Data.force, T20.Spoke.Data.weight, angular_sym D a b c]
  ring

def shortMixed (a b c : Cl) (u v w : Fraction) :=
  both D a b c u v w + both D b a c u w v + both D c a b v w u

theorem mixed_val (h : Fits D) (a b c : Cl) (u v w : Fraction) :
    val x y z (shortMixed D a b c u v w) =
      D.mixed a b c (val x y z u) (val x y z v) (val x y z w) := by
  simp only [shortMixed, T20.Spoke.Data.mixed, add_val, both_val _ _ _ D h, add_assoc]

open CAP.Bernstein
def sideAt (s : Bern.Span) (i : Fin 3) :=
  (lit s.l + lit (Bern.width s) * var i).divBy 10000
theorem sideAt_val (s : Bern.Span) (i : Fin 3) :
    val x y z (sideAt s i)=Bern.SpokeCone.arg s (![x,y,z] i) := by
  simp only [sideAt,divBy_val _ _ _ _ (by decide : 0<10000),add_val,mul_val,lit_val,var_val,Nat.cast_ofNat,Bern.SpokeCone.arg]

def expr (a b c : Cl) (s t r : Bern.Span) (off : ℤ) (den : ℕ) :=
  let u := sideAt s 0
  let v := sideAt t 1
  let w := sideAt r 2
  share D a b c u + share D a c b v + share D b c a w - shortMixed D a b c u v w -
    constant D a b c - (lit off).divBy den

theorem expr_val (h : Fits D) (a b c : Cl) (s t r : Bern.Span) (off : ℤ) (den : ℕ) (pos : 0<den) :
    val x y z (expr D a b c s t r off den) =
      D.slack a b c (Bern.SpokeCone.arg s x) (Bern.SpokeCone.arg t y) (Bern.SpokeCone.arg r z) - (off:ℝ)/den := by
  simp only [expr,add_val,sub_val,v_share _ _ _ _ h.hw h.hr,mixed_val _ _ _ D h,sideAt_val,
    constant,divBy_val _ _ _ _ (by decide : 0<2^48),divBy_val _ _ _ _ pos,lit_val,
    Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast,T20.Spoke.Data.slack,T20.Spoke.Data.constant]
  rfl

def check (a b c : Cl) (s t r : Bern.Span) (off : ℤ) (den W : ℕ) (P : Params) (p scale : ℕ) :=
  let f := expr D a b c s t r off den
  let g := Nat.gcd f.den scale
  Valence.Compact.front W P p && f.liftOk (Wide.wide W P) (Wide.table W P p) (f.den/g) (scale/g)

theorem sound {a b c : Cl} {s t r : Bern.Span} {off : ℤ} {den W : ℕ} {P : Params} {p scale : ℕ}
    (h : Fits D) (hd : 0<den) (ht : check D a b c s t r off den W P p scale=true)
    (hg : Bern.SpokeCone.GramValid P p s t r)
    (sz : 0<Bern.width s) (tz : 0<Bern.width t) (rz : 0<Bern.width r)
    (u v w : ℝ) (hu : s.contains (10*u)) (hv : t.contains (10*v)) (hw : r.contains (10*w))
    (ok : Feasible u v w) : (off:ℝ)/den ≤ D.slack a b c u v w := by
  simp only [check,Valence.Compact.front,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ht
  have e := lift_sound _ _ _ ht.2 ((hg u v w hu hv hw ok).trans_eq
    (Wide.evals ht.1.1.1.1 ht.1.1.1.2 ht.1.1.2 ht.1.2 _ _ _).symm)
  rw [expr_val _ _ _ _ h _ _ _ _ _ _ _ _ hd,Bern.SpokeCone.param sz hu,Bern.SpokeCone.param tz hv,
    Bern.SpokeCone.param rz hw] at e
  exact sub_nonneg.mp e
#print axioms sound
end T20.Spoke.Render
