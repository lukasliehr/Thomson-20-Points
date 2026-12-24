import T20.Gap.AffineWord
namespace T20.Separation.Poly
open CAP
noncomputable section

def affineAt (W q : ℕ) : Expr → ℤ
  | .lit n => n
  | .var i => kpt W q i
  | .neg u => -affineAt W q u
  | .plus u v => affineAt W q u + affineAt W q v
  | .times u v =>
    if Nat.beq (u.deg 2) 1 then linearMul W q u (affineAt W q v)
    else if Nat.beq (v.deg 2) 1 then linearMul W q v (affineAt W q u)
    else affineAt W q u * affineAt W q v

theorem affineAt_eq (W q : ℕ) (e : Expr) :
    affineAt W q e = signedAt (kpt W q) e := by
  induction e with
  | lit n => rfl
  | var i => rfl
  | neg u hu => rw [affineAt,signedAt,hu]
  | plus u v hu hv => rw [affineAt,signedAt,hu,hv]
  | times u v hu hv =>
    rw [affineAt,signedAt,hu,hv]
    split_ifs with a b
    · exact linearMul_eq _ _ _ _ (Nat.eq_of_beq_eq_true a).le
    · rw [linearMul_eq _ _ _ _ (Nat.eq_of_beq_eq_true b).le, mul_comm]
    · rfl
end
end T20.Separation.Poly

namespace T20.GapOrdinary.Chunks
open CAP.Bernstein T20.Separation.Poly T20.Crossing
noncomputable section

def fast (P : Params) (a : R) (d : ℕ) (z : ℤ) :=
  decide (affineAt P.V P.n.succ a.num * (d:ℤ) = (a.den:ℤ)*z)

theorem of_fast {P a d z} (h : fast P a d z = true) : Value P a d z := by
  unfold fast at h
  rw [affineAt_eq] at h
  exact of_decide_eq_true h
#print axioms of_fast
end
end T20.GapOrdinary.Chunks
