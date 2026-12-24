import T20.OctaSquareKernel
import T20.V16.Signed

namespace T20.Chamber.Sums
open CAP.Bernstein Finset T20.Octa T20.Octa.Squares T20.Separation.Poly
noncomputable section

/-- An integral coefficient cube checked against the sum of column squares. -/
structure Unit where
  form : WsosData.Block
  word : ℕ
  exponent : ℕ
  valid : signedCheck (params form.d) word 1 (squareE form)=true

def Unit.value (u : Unit) (x y z : ℝ) :=
  pEval (params u.form.d) u.word x y z / (2:ℝ)^(2*u.exponent)

theorem Unit.nonnegative (u : Unit) (x y z : ℝ) : 0 ≤ u.value x y z := by
  have h := T20.Separation.Poly.check_sound (signed_sound u.valid) x y z
  simp only [Nat.cast_one,one_mul,squareE,total_value,Expr.v_mul] at h
  rw [Unit.value,←h]
  exact div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (by positivity)

#print axioms Unit.nonnegative
end
end T20.Chamber.Sums
