import T20.Gap.SecondWord
namespace T20.Separation.Poly
open CAP
noncomputable section

def doubleAt (W q : ℕ) : Expr → ℤ
  | .lit n => n
  | .var i => kpt W q i
  | .neg u => -doubleAt W q u
  | .plus u v => doubleAt W q u + doubleAt W q v
  | .times u v =>
    if Nat.beq (u.deg 2) 1 then linearMul W q u (doubleAt W q v)
    else if Nat.beq (v.deg 2) 1 then linearMul W q v (doubleAt W q u)
    else if Nat.beq (u.deg 2) 2 then quadMul W q u (doubleAt W q v)
    else if Nat.beq (v.deg 2) 2 then quadMul W q v (doubleAt W q u)
    else doubleAt W q u * doubleAt W q v

theorem doubleAt_eq (W q : ℕ) (e : Expr) :
    doubleAt W q e = signedAt (kpt W q) e := by
  induction e with
  | lit n => rfl
  | var i => rfl
  | neg u hu => rw [doubleAt,signedAt,hu]
  | plus u v hu hv => rw [doubleAt,signedAt,hu,hv]
  | times u v hu hv =>
    rw [doubleAt,signedAt,hu,hv]
    split_ifs with a b c d
    · exact linearMul_eq _ _ _ _ (Nat.eq_of_beq_eq_true a).le
    · rw [linearMul_eq _ _ _ _ (Nat.eq_of_beq_eq_true b).le, mul_comm]
    · exact quadMul_eq _ _ _ _ (Nat.eq_of_beq_eq_true c).le
    · rw [quadMul_eq _ _ _ _ (Nat.eq_of_beq_eq_true d).le,mul_comm]
    · rfl
end
end T20.Separation.Poly

namespace T20.GapOrdinary.Chunks
open CAP.Bernstein T20.Separation.Poly T20.Crossing
noncomputable section

def secondFast (P : Params) (a : R) (d : ℕ) (z : ℤ) :=
  decide (doubleAt P.V P.n.succ a.num * (d:ℤ) = (a.den:ℤ)*z)

theorem of_double {P a d z} (h : secondFast P a d z = true) : Value P a d z := by
  unfold secondFast at h
  rw [doubleAt_eq] at h
  exact of_decide_eq_true h
#print axioms of_double
end
end T20.GapOrdinary.Chunks
