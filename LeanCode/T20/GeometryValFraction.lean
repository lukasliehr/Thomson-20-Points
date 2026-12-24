import T20.SepZonal
import Mathlib.Tactic.FieldSimp

/-!
# Rational polynomial expressions

This layer tracks a single common positive denominator and keeps the
numerator in the integer expression language used by the Kronecker checker.
-/
noncomputable section
namespace T20.Rank

open Separation.Poly CAP.Bernstein Finset

structure Fraction where
  num : Expr
  den : ℕ
  pos : 0 < den

namespace Fraction

def lit (k : ℤ) : Fraction := ⟨Zonal.const k, 1, Nat.zero_lt_one⟩
def var (i : Fin 3) : Fraction := ⟨.var i, 1, Nat.zero_lt_one⟩
def neg (p : Fraction) : Fraction := ⟨-p.num, p.den, p.pos⟩
def add (p q : Fraction) : Fraction :=
  let d := Nat.lcm p.den q.den
  ⟨.lit (d/p.den)*p.num + .lit (d/q.den)*q.num, d, Nat.lcm_pos p.pos q.pos⟩
def mul (p q : Fraction) : Fraction :=
  ⟨p.num * q.num, Nat.mul p.den q.den, Nat.mul_pos p.pos q.pos⟩
def divBy (p : Fraction) (n : ℕ) : Fraction :=
  ⟨p.num, p.den * (max 1 n), Nat.mul_pos p.pos (Nat.zero_lt_one.trans_le (le_max_left ..))⟩
instance : Add Fraction := ⟨add⟩
instance : Neg Fraction := ⟨neg⟩
instance : Sub Fraction := ⟨fun p q => p + -q⟩
instance : Mul Fraction := ⟨mul⟩
instance (n : ℕ) : OfNat Fraction n := ⟨lit n⟩

def val (x y z : ℝ) (p : Fraction) : ℝ := p.num.value x y z / p.den
variable (x y z : ℝ)

theorem lit_val (k : ℤ) : val x y z (lit k) = k := by
  simp [val,lit,Zonal.const_value]
theorem var_val (i : Fin 3) : val x y z (var i) = ![x,y,z] i := by
  simp [val,var,Expr.v_var]

private theorem lift_div {d k : ℕ} (h : d ∣ k) (hd : 0 < d) (hk : 0 < k) (u : ℝ) :
    (((k / d : ℕ) : ℝ) * u) / k = u / d :=
  have r : ((k / d : ℕ) : ℝ) * d = k := by exact_mod_cast Nat.div_mul_cancel h
  by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    rw [mul_right_comm, r, mul_comm]

theorem add_val (p q : Fraction) : val x y z (p+q) = val x y z p + val x y z q := by
  change val x y z (add p q) = _
  simp only [val, add, Expr.v_add, Expr.v_mul, Expr.v_lit, add_div,
    lift_div (Nat.dvd_lcm_left _ _) p.pos (Nat.lcm_pos p.pos q.pos),
    lift_div (Nat.dvd_lcm_right _ _) q.pos (Nat.lcm_pos p.pos q.pos)]

theorem neg_val (p : Fraction) : val x y z (-p) = -val x y z p := by
  change val x y z (neg p) = _
  simp only [val, neg, Expr.v_neg, neg_div]

theorem sub_val (p q : Fraction) : val x y z (p-q) = val x y z p - val x y z q :=
  (add_val x y z p (-q)).trans (by rw [neg_val, sub_eq_add_neg])

theorem mul_val (p q : Fraction) : val x y z (p*q) = val x y z p * val x y z q := by
  change val x y z (mul p q) = _
  simp only [val, mul, Nat.mul_eq, Nat.cast_mul, Expr.v_mul, div_mul_div_comm]

theorem divBy_val (p : Fraction) {n : ℕ} (h : 0 < n) :
    val x y z (p.divBy n) = val x y z p / n := by
  simp only [val, divBy, max_eq_right (show 1 ≤ n from h), Nat.cast_mul, div_div]

theorem zero_val : val x y z 0 = 0 := by simp [show (0 : Fraction) = lit 0 from rfl,lit_val]
theorem one_val : val x y z 1 = 1 := by simp [show (1 : Fraction) = lit 1 from rfl,lit_val]
theorem two_val : val x y z 2 = 2 := by simp [show (2 : Fraction) = lit 2 from rfl,lit_val]

/-- A final constant avoids an extra syntactic degree in each variable. -/
def horner (p : Fraction) : List ℤ → Fraction
  | [] => 0
  | [a] => lit a
  | a::b::s => lit a + p * horner p (b::s)

theorem horner_val (p : Fraction) : ∀ l : List ℤ,
    val x y z (horner p l) = Zonal.eval (val x y z p) l
  | [] => zero_val _ _ _
  | [a] => by simp only [horner, lit_val, Zonal.eval, mul_zero, add_zero]
  | a::b::s => by rw [horner, add_val, mul_val, horner_val p (b::s), lit_val]; conv_rhs => rw [Zonal.eval]

def total (f : ℕ → Fraction) : ℕ → Fraction :=
  Nat.rec (motive := fun _ => Fraction) 0 (fun k r => r + f k)

theorem total_val (f : ℕ → Fraction) (n : ℕ) :
    val x y z (total f n) = ∑ k : Fin n, val x y z (f k) := by
  induction n with
  | zero => simp [total,zero_val]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, show total f (n+1) = total f n + f n from rfl, add_val, ih]
    rfl

def liftOk (a : Fraction) (P : Params) (data c d : ℕ) : Bool :=
  Nat.ble 1 d && Separation.Poly.check P data c (.lit d * a.num)

theorem lift_sound {a : Fraction} {P : Params} {data c d : ℕ}
    (h : a.liftOk P data c d = true) (hp : 0 ≤ pEval P data x y z) : 0 ≤ val x y z a :=
  let ⟨hd,hc⟩ := Bool.and_eq_true_iff.mp h
  have h₁ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from Nat.le_of_ble_eq_true hd)
  have h₂ := Separation.Poly.check_sound hc x y z
  have h₃ := mul_nonneg (Nat.cast_nonneg c) hp
  have h₄ : 0 ≤ (d : ℝ) * a.num.value x y z := by
    simpa only [Expr.v_mul, Expr.v_lit] using! h₃.trans_eq h₂.symm
  div_nonneg (nonneg_of_mul_nonneg_right h₄ h₁) (Nat.cast_nonneg _)

end Fraction
end T20.Rank

