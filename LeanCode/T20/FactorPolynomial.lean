import T20.SepKronecker
import T20.SepZonal
namespace T20.FactorPolynomial
open Separation.Poly CAP.Bernstein
noncomputable section

/-- An integral trivariate expression with a positive rational denominator. -/
structure Form where
  expr : Expr
  den : Nat
  pos : 0<den

def val (f : Form) (x y z : ℝ) := f.expr.value x y z / f.den
def rat (a : ℚ) : Form := ⟨Rank.Zonal.const a.num,a.den,a.den_pos⟩
def integer (a : ℤ) : Form := ⟨Rank.Zonal.const a,1,by decide⟩
def axis (a : Fin 3) : Form := ⟨.var a,1,by decide⟩
def plus (a b : Form) : Form :=
  let d := a.den.lcm b.den
  ⟨Expr.lit (d/a.den)*a.expr + Expr.lit (d/b.den)*b.expr,d,Nat.lcm_pos a.pos b.pos⟩
def neg (a : Form) : Form := ⟨-a.expr,a.den,a.pos⟩
def sub (a b : Form) := plus a (neg b)
def mul (a b : Form) : Form := ⟨a.expr*b.expr,a.den*b.den,Nat.mul_pos a.pos b.pos⟩

theorem val_rat (q : ℚ) (x y z : ℝ) : val (rat q) x y z = (q:ℝ) := by
  simp [val,rat,Rank.Zonal.const_value,Rat.cast_def]

theorem val_integer (a : ℤ) (x y z : ℝ) : val (integer a) x y z = (a:ℝ) := by
  simp [val,integer,Rank.Zonal.const_value]

theorem val_plus (a b : Form) (x y z : ℝ) : val (plus a b) x y z = val a x y z + val b x y z := by
  let D := a.den.lcm b.den
  have eqA : D/a.den*a.den = D := Nat.div_mul_cancel (Nat.dvd_lcm_left ..)
  have eqB : D/b.den*b.den = D := Nat.div_mul_cancel (Nat.dvd_lcm_right ..)
  have A : ((D/a.den:Nat):ℝ)*a.den = D := by exact_mod_cast eqA
  have B : ((D/b.den:Nat):ℝ)*b.den = D := by exact_mod_cast eqB
  have ha : (0:ℝ) < a.den := by exact_mod_cast a.pos
  have hb : (0:ℝ) < b.den := by exact_mod_cast b.pos
  have hd : (0:ℝ) < D := by exact_mod_cast Nat.lcm_pos a.pos b.pos
  simp only [plus,val,Expr.v_add,Expr.v_mul,Expr.v_lit]
  change (↑(D/a.den)*_+↑(D/b.den)*_)/(D:ℝ) = _ + _
  field_simp
  linear_combination (a.expr.value x y z * b.den)*A + (b.expr.value x y z * a.den)*B

theorem val_neg (a : Form) (x y z : ℝ) : val (neg a) x y z = -val a x y z := by simp [val,neg,Expr.v_neg]; ring
theorem val_sub (a b : Form) (x y z : ℝ) : val (sub a b) x y z = val a x y z-val b x y z := by simp [sub,val_plus,val_neg,sub_eq_add_neg]
theorem val_mul (a b : Form) (x y z : ℝ) : val (mul a b) x y z = val a x y z*val b x y z := by
  simp [val,mul,Expr.v_mul,div_eq_mul_inv];ring

def sum (f : Nat → Form) : Nat → Form
  | 0 => integer 0
  | n+1 => plus (sum f n) (f n)
theorem val_sum (f : Nat → Form) (n : Nat) (x y z : ℝ) :
    val (sum f n) x y z = ∑ i ∈ Finset.range n,val (f i) x y z := by
  induction n with
  | zero => simp [sum,val_integer]
  | succ n ih => rw [sum,val_plus,ih,Finset.sum_range_succ]

def params (degree bits : Nat) : Params := ⟨degree,bits,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1⟩
def equal (degree bits : Nat) (a b : Form) := check (params degree bits) 0 0 (sub a b).expr

theorem equal_sound {d w : Nat} {a b : Form} (h : equal d w a b = true) (x y z : ℝ) :
    val a x y z = val b x y z := by
  have hz := check_sound h x y z
  have eq : val (sub a b) x y z = 0 := by simp only [val,hz,Nat.cast_zero,zero_mul,zero_div]
  exact sub_eq_zero.mp ((val_sub a b x y z).symm.trans eq)

end
end T20.FactorPolynomial
