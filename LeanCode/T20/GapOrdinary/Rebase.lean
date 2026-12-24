import T20.GapOrdinary.Chunks

noncomputable section
namespace T20.GapOrdinary.Chunks
open CAP.Bernstein
open T20.Crossing (R)

variable {P : Params} {a : R} {d e : ℕ} {x y : ℤ}

theorem Value.rebase (ha : Value P a d x) (hd : 0 < d) (same : x * (e:ℤ) = y * (d:ℤ)) :
    Value P a e y := by
  apply mul_right_cancel₀ (show (d:ℤ) ≠ 0 by exact_mod_cast hd.ne')
  rw [mul_right_comm, show Separation.Poly.signedAt _ _ * (d:ℤ) = (a.den:ℤ) * x from ha,
    mul_assoc, same, mul_assoc]

#print axioms Value.rebase

end T20.GapOrdinary.Chunks
