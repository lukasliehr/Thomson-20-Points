import T20.GeometryValData

/-! Exact rendering of all four types of triple. Indices of the three
variables, in order, are (i,j), (i,k), and (j,k). -/
noncomputable section
namespace T20.Valence.Render
open T20.Inner Rank Rank.Fraction Curves Finset

variable (x y z : ℝ)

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

variable (D : Data)
def zn (a : Cl) (m r : ℕ) := (lit (D.zraw a m r)).divBy (2^48)

theorem v_zn (a : Cl) (m r : ℕ) : val x y z (zn D a m r) = D.zcol a m r := by
  rw [zn, divBy_val _ _ _ _ (by decide : 0<2^48), lit_val, Nat.cast_pow, Nat.cast_ofNat, Data.zcol]

def zval (a b : Cl) (t : Fraction) :=
  sum 18 fun m => sum 3 fun r => zn D a m r * zn D b m r * harmonic m t

def trace (a : Cl) :=
  sum 18 fun m => sum 3 fun r => zn D a m r * zn D a m r

def zone (a b : Cl) (t : Fraction) :=
  zval D a b t + (trace D a + trace D b).divBy 38

theorem v_zone (a b : Cl) (t : Fraction) :
    val x y z (zone D a b t) = D.zone a b (val x y z t) := by
  simp only [zone, zval, trace, v_sum, add_val, mul_val, harmonic_val,
    divBy_val _ _ _ _ (by decide : 0 < 38), v_zn, Data.zone, Data.trace, Data.zval, pow_two,
    Nat.cast_ofNat]

def amp (a b : Cl) (m r : ℕ) (u : Fraction) :=
  sc (D.column a b m r) (argPoly u)

def angular (a b c : Cl) (u v w : Fraction) :=
  total (fun m => total (fun r => amp D a b m r u * amp D a c m r v) 12 *
    (recQ u v w m).1) 11

theorem v_angular (a b c : Cl) (u v w : Fraction) :
    val x y z (angular D a b c u v w) = D.angular a b c (val x y z u) (val x y z v) (val x y z w) := by
  simp only [angular, amp, total_val, mul_val, v_sc, v_arg, (recQ_val _ _ _ _ _ _ _).1,
    Data.angular, Data.amp, sum_mul]

def force (a b : Cl) (u v w : Fraction) :=
  (w-u*v) * sc (D.directed a b) (argPoly u) * approx D.inv v + loss D.inv * norm (D.directed a b)

def term (a b c : Cl) (u v w : Fraction) :=
  angular D a b c u v w + force D a b u v w

theorem v_term (hw : D.inv.lo < D.inv.hi) (a b c : Cl) (u v w : Fraction) :
    val x y z (term D a b c u v w) = D.term a b c (val x y z u) (val x y z v) (val x y z w) := by
  simp only [term, force, add_val, mul_val, sub_val, v_sc, v_arg, v_approx _ _ _ _ hw, v_norm,
    v_angular, v_loss, Data.term, Data.force, Data.weight]

def mixed (a b c : Cl) (u v w : Fraction) :=
  term D a b c u v w + term D a c b v u w + term D b a c u w v +
  term D b c a w u v + term D c a b v w u + term D c b a w v u

theorem v_mixed (hw : D.inv.lo < D.inv.hi) (a b c : Cl) (u v w : Fraction) :
    val x y z (mixed D a b c u v w) = D.mixed a b c (val x y z u) (val x y z v) (val x y z w) := by
  simp only [mixed, Data.mixed, add_val, v_term x y z D hw]

def basic (a b : Cl) (u : Fraction) :=
  approx (D.rad (edge a b)) u - loss (D.rad (edge a b)) -
  angular D a b b u u 1 - angular D b a a u u 1

theorem v_basic (hw : ∀ e, (D.rad e).lo < (D.rad e).hi) (a b : Cl) (u : Fraction) :
    val x y z (basic D a b u) = D.basic a b (val x y z u) := by
  simp only [basic, Data.basic, sub_val, v_approx _ _ _ _ (hw _), v_loss, v_angular, one_val]

end T20.Valence.Render

