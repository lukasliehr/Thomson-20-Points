import T20.FaceLeaf0Book
import T20.FaceNonedgeColumns

namespace T20.FaceLeaf0
open Finset
noncomputable section
def g (h : Fin 190) (k : Fin 7) := coeff h k
def threshold (h : Fin 190) := 262144*fee h + diagLoss h
def slot (h : Fin 190) : Fin 12 := ⟨classId h, (classes h).2.2.1⟩
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem booked : ∀ h : Fin 190, if classId h = 0 then fee h = 0 else
    (∑ k, |g h k|) ≤ 2^34 ∧ |threshold h| ≤ 2^63 ∧
    Pair.maskOK 448 (Pair.encoded 448 (FaceNonedge.col (slot h)) (g h) 0 (threshold h)) = true := by decide +kernel

/-- Every row of the 448-row Bernstein table for every nonedge contributes at least its booked fee. -/
theorem nonedges (h : Fin 190) (ne : classId h ≠ 0) (row : Fin 448) :
    fee h * 262144 ≤ (∑ k : Fin 7, coeff h k * FaceNonedge.entry (slot h) row k) - diagLoss h := by
  have ok := booked h
  rw [if_neg ne] at ok
  have lower := FaceNonedge.lower (slot h) (g h) (threshold h) (FaceNonedge.all_bind _) ok.1 ok.2.1 ok.2.2 row
  dsimp only [threshold,g] at lower
  linarith
#print axioms nonedges
end
end T20.FaceLeaf0
