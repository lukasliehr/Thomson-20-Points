import T20.Contact.CountFeatures

/-! The pair and mixed contributions in Section 6, in the same normalization
as the three-point Bernstein data. -/
noncomputable section
namespace T20.Counts.Code
open Rank Rank.Fraction
variable (x y z : ℝ) (D : Data) (s t w : Input)

def curve (a : Curves.Curve) (s : Input) := series a.terms s a.prec
def linear (a : Curves.Curve) (s : Input) := series a.force s (a.prec+1)
def linBound (a : Curves.Curve) :=
  (lit (((a.force.map Int.natAbs).sum : ℕ) : ℤ)).divBy (2^(a.prec+1))

theorem curve_val (a : Curves.Curve) (ha : fitBox a s.e) :
    val x y z (curve a s) = a.approx (s.point x y z).t := by
  rw [curve, series_val, Curves.Curve.approx, correct_arg (s.point x y z) a ha]

theorem linear_val (a : Curves.Curve) (ha : fitBox a s.e) :
    val x y z (linear a s) = a.linear (s.point x y z).t := by
  rw [linear, series_val, Curves.Curve.linear, correct_arg (s.point x y z) a ha]

theorem linBound_val (e : Bool) : val x y z (linBound (D.rad e)) = D.bound e := by
  rw [linBound, divBy_val _ _ _ _ (Nat.two_pow_pos _), lit_val, Int.cast_natCast,
    Nat.cast_pow, Nat.cast_ofNat, Data.bound]

def pair : Fraction :=
  curve (D.rad s.e) s - err (D.rad s.e) -
    2 * kernel D s s 1 - 2 * zone D s.T

theorem pair_val (hd : ChartOK D) :
    val x y z (pair D s) = D.pair (s.point x y z) := by
  simp only [pair, sub_val, mul_val, two_val, curve_val x y z s _ (hd s.e).1, err_val,
    kernel_val x y z D s s 1 ⟨false,1⟩ (one_val x y z), zone_val, t_val, Data.pair]
  rfl

def correction : Fraction :=
  (w.T - s.T*t.T) * linear (D.rad s.e) s * curve (D.inv t.e) t -
    linBound (D.rad s.e) * err (D.inv t.e)

theorem correction_val (hd : ChartOK D) :
    val x y z (correction D s t w) =
      D.correction (s.point x y z) (t.point x y z) (w.point x y z) := by
  simp only [correction, sub_val, mul_val, t_val, linear_val x y z s _ (hd s.e).1,
    curve_val x y z t _ (hd t.e).2, linBound_val, err_val, Data.correction]
  rfl

def term : Fraction := kernel D s t w.T - correction D s t w

def mixed : Fraction :=
  term D s t w + term D t s w + term D s w t + term D w s t + term D t w s + term D w t s

theorem term_val (hd : ChartOK D) :
    val x y z (term D s t w) =
      D.term (s.point x y z) (t.point x y z) (w.point x y z) := by
  rw [term, sub_val, kernel_val _ _ _ _ _ _ _ _ (t_val _ _ _ w), correction_val _ _ _ _ _ _ _ hd, Data.term]

theorem mixed_val (hd : ChartOK D) :
    val x y z (mixed D s t w) =
      D.mixed (s.point x y z) (t.point x y z) (w.point x y z) := by
  simp only [mixed, add_val, term_val _ _ _ _ _ _ _ hd, Data.mixed]

end T20.Counts.Code

