import T20.Contact.CountAlg
import T20.Contact.CountSumExpr

/-! The symbolic root and zonal expressions used in the C06 identities. -/
noncomputable section
namespace T20.Counts.Code
open Rank Rank.Fraction Separation.Poly
variable (x y z : ℝ)

def column (B : Split) (s : Input) (i : ℕ) : Fraction :=
  (integer (colExpr B s.e i s.E)).divBy (2^49)

theorem column_val (B : Split) (s : Input) (i : ℕ) :
    val x y z (column B s i) = col B i (s.point x y z) := by
  rw [column, divBy_val _ _ _ _ (Nat.two_pow_pos 49), integer_val, Nat.cast_pow, Nat.cast_ofNat]
  exact colExpr_value B (s.point x y z) i s.E x y z (e_val x y z s)

def squareSum (B : Split) (s : Input) : Fraction :=
  natSum 13 fun i => sqr (column B s i.val)

theorem squareSum_val (B : Split) (s : Input) :
    val x y z (squareSum B s) = sos B (s.point x y z) := by
  simp only [squareSum, natSum_val, sqr_val, column_val, sos]

def kernel (D : Data) (s t : Input) (v : Fraction) : Fraction :=
  natSum 13 fun m =>
    let b := D.roots.getD m.val ([],[])
    (natSum 18 fun r => column b s r.val * column b t r.val) * circ s.T t.T v m.val

theorem kernel_val (D : Data) (s t : Input) (v : Fraction) (w : Side) (hw : val x y z v = w.t) :
    val x y z (kernel D s t v) = D.kernel (s.point x y z) (t.point x y z) w := by
  simp only [kernel, natSum_val, mul_val, column_val, circ_val, t_val, hw,
    Data.kernel, Data.amp, Finset.sum_mul]

def fitBox (a : Curves.Curve) (e : Bool) : Prop :=
  if e then a.lo = 1425 ∧ a.hi = 1778 else a.lo = 0 ∧ a.hi = 1425

def ChartOK (D : Data) : Prop :=
  ∀ e, fitBox (D.rad e) e ∧ fitBox (D.inv e) e

theorem correct_arg (s : Side) (a : Curves.Curve) (ha : fitBox a s.e) :
    a.arg s.t = s.normArg := by
  cases e : s.e <;> simp [fitBox,e] at ha
  all_goals norm_num [Curves.Curve.arg,Side.normArg,e,ha.1,ha.2] <;> ring

def series (cs : List ℤ) (s : Input) (p : ℕ) :=
  (integer (seriesExpr cs s.E)).divBy (2^p)

theorem series_val (cs : List ℤ) (s : Input) (p : ℕ) :
    val x y z (series cs s p) = Curves.seriesR cs (s.point x y z).normArg / 2^p := by
  rw [series, divBy_val _ _ _ _ (Nat.two_pow_pos p), integer_val, seriesExpr_value,
    e_val, Nat.cast_pow, Nat.cast_ofNat]

def err (a : Curves.Curve) := (lit a.err).divBy (2^a.prec)

theorem err_val (a : Curves.Curve) : val x y z (err a) = a.loss := by
  rw [err, divBy_val _ _ _ _ (Nat.two_pow_pos a.prec), lit_val, Int.cast_natCast,
    Nat.cast_pow, Nat.cast_ofNat, Curves.Curve.loss]

end T20.Counts.Code

