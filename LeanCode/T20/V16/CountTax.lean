import T20.V16.CountTerms

/-! Affine corrections and force multipliers for the two count inequalities. -/
noncomputable section
namespace T20.V16.Code
open Rank Rank.Fraction
variable (x y z : ℝ) (D : Data) (s t w : Input)

def flag (i : Input) := lit (i.e.toNat : ℤ)

theorem flag_val (d : Input) : val x y z (flag d) = bit (d.point x y z) := by
  simp [flag, lit_val, bit, Input.point, chart]

def charge : Fraction :=
  ((2*(flag s-lit 4)).divBy 18 + flag t + flag w) * squareSum D.lowF s +
  ((2*(lit 7-flag s)).divBy 18 - flag t - flag w) * squareSum D.highF s +
  ((2:Fraction).divBy 18 - flag t*flag w) * flag s * (squareSum D.commonF s - series D.spoke s 49)

theorem charge_val :
    val x y z (charge D s t w) =
      D.tax (s.point x y z) (t.point x y z) (w.point x y z) := by
  simp only [charge, add_val, sub_val, mul_val, divBy_val _ _ _ _ (by decide : 0 < 18),
    flag_val, lit_val, two_val, squareSum_val, Data.tax, Data.lo, Data.hi, Data.common, series_val, Data.spokePrice,
    Nat.cast_ofNat, Int.cast_ofNat]

structure Constants where
  c : ℤ
  a : ℤ
  b : ℤ
  g : ℤ
  d : ℤ
  l₀ : ℤ
  l₁ : ℤ
  l₂ : ℤ
  l₃ : ℤ

structure Bind (M : Constants) (D : Data) : Prop where
  c : (M.c:ℝ) = D.c
  a : (M.a:ℝ) = D.a
  b : (M.b:ℝ) = D.b
  g : (M.g:ℝ) = D.g
  d : (M.d:ℝ) = D.d
  z0 : (M.l₀:ℝ) = D.l₀
  z1 : (M.l₁:ℝ) = D.l₁
  z2 : (M.l₂:ℝ) = D.l₂
  z3 : (M.l₃:ℝ) = D.l₃

variable (M : Constants)

def affine : Fraction :=
  let a := flag s
  let b := flag t
  let c := flag w
  ((lit M.a * (a+b+c)).divBy 18 +
     lit M.b * (a*b*c) + lit M.g * (a*b+a*c+b*c) + (lit M.d).divBy 1140).divBy (2^49)

theorem affine_val (hb : Bind M D) :
    val x y z (affine s t w M) = D.affine (s.point x y z) (t.point x y z) (w.point x y z) := by
  simp only [affine, add_val, mul_val, lit_val, flag_val,
    divBy_val _ _ _ _ (Nat.two_pow_pos 49), divBy_val _ _ _ _ (by decide : 0 < 18),
    divBy_val _ _ _ _ (by decide : 0 < 1140), Nat.cast_ofNat, Nat.cast_pow,
    hb.a, hb.b, hb.g, hb.d, Data.affine, edgeSum, wedgeSum, triSum]

def fine (j : ℕ) : Fraction :=
  (lit (if j = 0 then M.l₀ else if j = 1 then M.l₁ else if j = 2 then M.l₂ else M.l₃)).divBy (10^9)

theorem fine_val (hb : Bind M D) (j : ℕ) :
    val x y z (fine M j) = D.loss j := by
  simp only [fine, Data.loss, divBy_val _ _ _ _ (by decide : 0 < 10^9), lit_val,
    apply_ite (fun a : ℤ => (a:ℝ)), hb.z0, hb.z1, hb.z2, hb.z3, Nat.cast_pow, Nat.cast_ofNat]

def credit : Fraction :=
  affine s t w M + fine M (s.e.toNat + t.e.toNat + w.e.toNat) -
    (charge D s t w + charge D t s w + charge D w s t)

def slack : Fraction :=
  (-(lit M.c)).divBy (2^49) + (pair D s + pair D t + pair D w).divBy 18 +
    credit D s t w M - mixed D s t w

theorem credit_val (hb : Bind M D) :
    val x y z (credit D s t w M) =
    D.credit (s.point x y z) (t.point x y z) (w.point x y z) := by
  simp only [credit, add_val, sub_val, affine_val x y z D _ _ _ M hb,
    fine_val x y z D M hb, charge_val, Data.credit]
  rfl

theorem slack_val (hd : ChartOK D) (hb : Bind M D) :
    val x y z (slack D s t w M) =
      D.slack (s.point x y z) (t.point x y z) (w.point x y z) := by
  simp only [slack, add_val, sub_val, divBy_val _ _ _ _ (Nat.two_pow_pos 49),
    divBy_val _ _ _ _ (by decide : 0 < 18), Nat.cast_pow, Nat.cast_ofNat, neg_val, lit_val, hb.c,
    pair_val x y z D _ hd, credit_val x y z D s t w M hb, mixed_val x y z D s t w hd, Data.slack]

end T20.V16.Code

