import T20.SepKronecker

import CAP.UniPos.PolySound

/-! Rational arithmetic circuits with exact signed coefficient checks. -/
open T20.Separation.Poly
open CAP.Bernstein
namespace T20.CrossStretch
def stretch (a b : ℕ) := Nat.div b (Nat.gcd a b)
theorem stretch_pos (a b : ℕ) (hb : 0<b) : 0<stretch a b :=
  Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) (Nat.gcd_pos_of_pos_right a hb)
theorem stretch_eq (a b : ℕ) : a*stretch a b=b*stretch b a := by
  change a*(b/Nat.gcd a b)=b*(a/Nat.gcd b a)
  rw [←Nat.mul_div_assoc a (Nat.gcd_dvd_right a b),←Nat.mul_div_assoc b (Nat.gcd_dvd_right b a),mul_comm a b,Nat.gcd_comm a b]
end T20.CrossStretch
open T20.CrossStretch
noncomputable section
namespace T20.Crossing

structure R where
  num : Expr
  den : ℕ
  pos : 0 < den

namespace R

def val (a : R) (x y z : ℝ) : ℝ := a.num.value x y z / (a.den:ℝ)

def onevar (i : Fin 3) : R := ⟨.var i,1,Nat.one_pos⟩

def nat (n : ℕ) : R := ⟨.lit n,1,Nat.one_pos⟩

def neg (a : R) : R := ⟨-a.num, a.den, a.pos⟩

def add (a b : R) : R :=
  ⟨Expr.lit (stretch a.den b.den) * a.num + Expr.lit (stretch b.den a.den) * b.num,
   a.den * stretch a.den b.den, Nat.mul_pos a.pos (stretch_pos _ _ b.pos)⟩

def mul (a b : R) : R := ⟨a.num*b.num, a.den*b.den, Nat.mul_pos a.pos b.pos⟩

def divide (a : R) (n : ℕ) : R := ⟨a.num,a.den*(max 1 n),Nat.mul_pos a.pos (Nat.le_max_left _ _)⟩

instance : Neg R := ⟨neg⟩
instance : Add R := ⟨add⟩
instance : Mul R := ⟨mul⟩
instance : Sub R := ⟨fun a b => add a (neg b)⟩

def power (a : R) : ℕ → R
  | 0 => nat 1
  | n+1 => a * power a n

instance : Pow R ℕ := ⟨power⟩

def int (k : ℤ) : R := nat k.toNat - nat (-k).toNat

def sum (f : ℕ → R) : ℕ → R
  | 0 => nat 0
  | n+1 => sum f n + f n

@[simp] theorem val_var (i : Fin 3) (x y z : ℝ) : (onevar i).val x y z = ![x,y,z] i := by
  simp [val,onevar,Expr.v_var]

@[simp] theorem val_nat (n : ℕ) (x y z : ℝ) : (nat n).val x y z = n := by
  simp [val,nat,Expr.v_lit]

theorem val_div (a : R) (n : ℕ) (hn : 0 < n) (x y z : ℝ) :
    (divide a n).val x y z = a.val x y z / n := by
  simp only [divide,val,max_eq_right (show 1 ≤ n from hn),Nat.cast_mul,div_div]

@[simp] theorem val_neg (a : R) (x y z : ℝ) : (-a).val x y z = -a.val x y z := by
  change (-a.num).value x y z / (a.den:ℝ) = _
  rw [Expr.v_neg, neg_div, val]

@[simp] theorem val_mul (a b : R) (x y z : ℝ) :
    (a*b).val x y z = a.val x y z * b.val x y z := by
  change (a.num*b.num).value x y z / ((a.den*b.den:ℕ):ℝ) = _
  rw [Expr.v_mul,Nat.cast_mul,val,val,div_mul_div_comm]

theorem stretch_val {d e : ℕ} (hd : 0 < d) (he : 0 < e) (x y : ℝ) :
    (stretch d e * x + stretch e d * y) / ((d:ℝ) * stretch d e) =
      x / (d:ℝ) + y / (e:ℝ) := by
  have h : (d:ℝ)*stretch d e = (e:ℝ)*stretch e d := by exact_mod_cast stretch_eq d e
  have hp : 0 < (stretch d e:ℝ) := by exact_mod_cast stretch_pos d e he
  exact
    have hh : 0 < (stretch e d:ℝ) := by exact_mod_cast stretch_pos e d hd
    (add_div _ _ _).trans (congrArg₂ (· + ·)
      (by rw [mul_comm (d:ℝ),mul_div_mul_left _ _ hp.ne'])
      (by rw [h,mul_comm (e:ℝ),mul_div_mul_left _ _ hh.ne']))

@[simp] theorem val_add (a b : R) (x y z : ℝ) :
    (a+b).val x y z = a.val x y z + b.val x y z := by
  change (add a b).val x y z = _
  simpa only [add,val,Expr.v_add,Expr.v_mul,Expr.v_lit,Nat.cast_mul] using
    stretch_val a.pos b.pos (a.num.value x y z) (b.num.value x y z)

@[simp] theorem val_sub (a b : R) (x y z : ℝ) :
    (a-b).val x y z = a.val x y z - b.val x y z :=
  (val_add a (-b) x y z).trans (by rw [val_neg, sub_eq_add_neg])

@[simp] theorem val_int (k : ℤ) (x y z : ℝ) : (int k).val x y z = k := by
  simp only [int,val_sub,val_nat]
  simpa only [Int.cast_sub,Int.cast_natCast] using!
    congrArg (fun a : ℤ => (a:ℝ)) (Int.toNat_sub_toNat_neg k)

@[simp] theorem val_pow (a : R) (n : ℕ) (x y z : ℝ) :
    (a^n).val x y z = a.val x y z ^ n := by
  change (power a n).val x y z = _
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power, val_mul, ih, pow_succ']

@[simp] theorem val_sum (f : ℕ → R) (n : ℕ) (x y z : ℝ) :
    (sum f n).val x y z = ∑ i ∈ Finset.range n, (f i).val x y z := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,val_add,ih,Finset.sum_range_succ]

def agreesR (a : R) (P : Params) (data d : ℕ) : Bool :=
  Separation.Poly.check P data (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)

theorem agreesR_sound {a : R} {P : Params} {data d : ℕ} (hd : 0 < d)
    (h : a.agreesR P data d = true) (x y z : ℝ) :
    a.val x y z = pEval P data x y z / (d:ℝ) := by
  have hm := Separation.Poly.check_sound h x y z
  rw [Expr.v_mul, Expr.v_lit] at hm
  exact
    have hs : (a.den:ℝ)*stretch a.den d = d * (stretch d a.den:ℝ) :=
      by exact_mod_cast stretch_eq a.den d
    have hp : 0 < (stretch a.den d:ℝ) := by exact_mod_cast stretch_pos _ _ hd
    (div_eq_div_iff (by exact_mod_cast a.pos.ne' : (a.den:ℝ) ≠ 0)
      (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 0)).mpr
        (mul_left_cancel₀ hp.ne' (by linear_combination (d:ℝ)*hm - pEval P data x y z * hs))

def zeroParams : Params := ⟨58,1536,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1⟩
def zeroTest (a : R) : Bool := Separation.Poly.check zeroParams 0 0 a.num

theorem zero_sound {a : R} (h : zeroTest a = true) (x y z : ℝ) : a.val x y z = 0 := by
  rw [val, Separation.Poly.check_sound h]
  simp

def polynomial (P : CAP.UniPos.PParams) (data : ℕ) :=
  sum (fun j => int (CAP.UniPos.coefZG P data j) * (onevar 0 ^ j)) (P.n+1)

theorem polynomial_val (P : CAP.UniPos.PParams) (data : ℕ) (x : ℝ) :
    (polynomial P data).val x 0 0 = CAP.UniPos.pEvalG P data x := by
  simp [polynomial, CAP.UniPos.pEvalG]
end R
end T20.Crossing

