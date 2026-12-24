import T20.Gap.Entered
open CAP CAP.Bernstein T20.CrossStretch T20.Separation.Poly
namespace T20.Gap.Marked
open T20.GapOrdinary T20.GapOrdinary.Chunks
open T20.Crossing (R)
noncomputable section

/-- Resolve the Boolean factors on abstract inputs so elaboration does not
try to normalize a complete marked circuit when inferring the conjunction. -/
theorem of_pieces {P : Params} {s : R} {X D d : ℕ} {v : ℤ}
    (a : Value P s D v) (pos : 0 < D)
    (recEq : v*(d:ℤ) = ((X:ℤ)-(bias P:ℤ))*(D:ℤ))
    (wide : Nat.ble 1 P.V = true) (ok : dataOk P X = true)
    (deg : degOK P.n.succ (Expr.lit (stretch s.den d) * s.num) = true)
    (bits : bitsOK P (stretch d s.den) (Expr.lit (stretch s.den d) * s.num) = true) :
    packed s P X d = true := by
  have bound : Chunks.bounds s P X d = true := by
    rw [Chunks.bounds]
    simp only [wide,ok,deg,bits,Bool.and_true]
  exact (a.rebase pos recEq).checked bound

#print axioms of_pieces
end
end T20.Gap.Marked
