import T20.Contact.CountSumData

/-! Integer Chebyshev columns for the polynomial identity check. -/
noncomputable section
namespace T20.Counts
open Finset Separation.Poly CAP.Wsos Rank

def chebExpr (e : Expr) : ℕ → Expr
  | 0 => .lit 1
  | 1 => e
  | n+2 => Expr.lit 2 * e * chebExpr e (n+1) - chebExpr e n

theorem chebExpr_value (e : Expr) (x y z : ℝ) :
    ∀ n, (chebExpr e n).value x y z = tV (e.value x y z) n
  | 0 => by simp [chebExpr,tV,Expr.v_lit]
  | 1 => by simp [chebExpr,tV]
  | n+2 => by rw [chebExpr,Zonal.sub_value,Expr.v_mul,Expr.v_mul,Expr.v_lit,
      Nat.cast_ofNat,chebExpr_value e x y z (n+1),chebExpr_value e x y z n,tV]

def sumExpr (f : ℕ → Expr) : ℕ → Expr
  | 0 => .lit 0
  | n+1 => sumExpr f n + f n

theorem sumExpr_value (f : ℕ → Expr) (x y z : ℝ) :
    ∀ n, (sumExpr f n).value x y z = ∑ i ∈ Finset.range n, (f i).value x y z
  | 0 => by simp [sumExpr,Expr.v_lit]
  | n+1 => by rw [sumExpr,Expr.v_add,sumExpr_value f x y z n,sum_range_succ]

def seriesExpr (cs : List ℤ) (e : Expr) : Expr :=
  sumExpr (fun n => Zonal.const (cs.getD n 0) * chebExpr e n) cs.length

theorem seriesExpr_value (cs : List ℤ) (e : Expr) (x y z : ℝ) :
    (seriesExpr cs e).value x y z = Curves.seriesR cs (e.value x y z) := by
  simp only [seriesExpr,sumExpr_value,Expr.v_mul,Zonal.const_value,chebExpr_value,
    Curves.seriesR,← Fin.sum_univ_eq_sum_range]

def colExpr (P : Split) (b : Bool) (n : ℕ) (e : Expr) :=
  seriesExpr (coeffs P b n) e

theorem colExpr_value (P : Split) (s : Side) (n : ℕ) (e : Expr) (x y z : ℝ)
    (he : e.value x y z = s.normArg) :
    (colExpr P s.e n e).value x y z / 2^49 = col P n s := by
  rw [colExpr,seriesExpr_value,he,col]

end T20.Counts
