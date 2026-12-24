import T20.Contact.CountSumData

/-! Exact polynomial representation of the C06 slack on a typed triple. -/
noncomputable section
namespace T20.Counts.Code
open Rank Rank.Fraction Separation.Poly T20.Inner

variable (x y z : ℝ)

def integer (p : Expr) : Fraction := ⟨p, 1, Nat.zero_lt_one⟩

theorem integer_val (p : Expr) : val x y z (integer p) = p.value x y z := by
  simp [integer, val]

def circ (u v t : Fraction) (m : ℕ) := (recQ u v t m).1
theorem circ_val (u v t : Fraction) (m : ℕ) :
    val x y z (circ u v t m) = Q m (val x y z u) (val x y z v) (val x y z t) :=
  (recQ_val x y z u v t m).1

def sqr (v : Fraction) := v * v

theorem sqr_val (v : Fraction) :
    val x y z (sqr v) = val x y z v ^ 2 := by rw [sqr, mul_val, sq]

def natSum (n : ℕ) [NeZero n] (f : Fin n → Fraction) :=
  Fraction.total (fun i => f (Fin.ofNat n i)) n

theorem natSum_val (n : ℕ) [NeZero n] (f : Fin n → Fraction) :
    val x y z (natSum n f) = ∑ i, val x y z (f i) := by
  simp [natSum, total_val, Fin.ofNat, Nat.mod_eq_of_lt]

def zone (D : Data) (u : Fraction) : Fraction :=
  natSum 24 fun i =>
    let l := wideLeg i
    sqr ((lit ((D.Z.getD i.val 0:ℕ) : ℤ)).divBy (2^49)) *
      (horner u l.num).divBy l.denominator

theorem zone_val (D : Data) (u : Fraction) :
    val x y z (zone D u) = wideSum D.z (val x y z u) :=
  have hd := wideLeg_den
  by
    simp only [zone, natSum_val, mul_val, sqr_val, divBy_val _ _ _ _ (hd _),
      divBy_val _ _ _ _ (by decide : 0 < 2^49), horner_val, lit_val,
      wideSum, Data.z, Zonal.Formula.val, Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast]

def sideT (e : Bool) (u : Fraction) :=
  (lit (span e).l + lit (Bern.width (span e))*u).divBy 1000

theorem sideT_val (e : Bool) (u : Fraction) :
    val x y z (sideT e u) = (chart e (val x y z u)).t := by
  rw [sideT, divBy_val _ _ _ _ (by decide : 0 < 1000), add_val, mul_val, lit_val, lit_val]
  simp [chart,Bern.arg]


structure Input where
  e : Bool
  i : Fin 3

def Input.point (d : Input) : Side := chart d.e (![x,y,z] d.i)
def Input.T (d : Input) : Fraction := sideT d.e (var d.i)
def Input.E (d : Input) : Expr := .lit 2 * .var d.i - .lit 1

theorem t_val (d : Input) : val x y z d.T = (d.point x y z).t := by
  simp only [Input.T, sideT_val, var_val, Input.point]

theorem e_val (d : Input) : d.E.value x y z = (d.point x y z).normArg := by
  simp only [Input.E, Zonal.sub_value, Expr.v_mul, Expr.v_lit, Expr.v_var, Input.point,
    arg_chart, Nat.cast_ofNat, Nat.cast_one]

end T20.Counts.Code

