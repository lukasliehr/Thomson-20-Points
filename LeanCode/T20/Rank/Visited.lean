import T20.Rank.MarkedNodes
import T20.RankSelectedCells
namespace T20.RankAngles
open RankVisit FineCells
noncomputable section
set_option maxHeartbeats 2000000

def Reached (i j k : Fin 128) :=
  (cellFlags i).testBit (8*(j.val*128+k.val))=true

theorem available {i j k : Fin 128} (h : Reached i j k) :
    (∀ p : Fin 8, supportNode 32 (FineCells.sub (m:=32) i (p.val.testBit 0)).val
      (FineCells.sub (m:=32) j (p.val.testBit 1)).val (FineCells.sub (m:=32) k (p.val.testBit 2)).val
      (nodeRows (FineCells.sub (m:=32) i (p.val.testBit 0)) (FineCells.sub (m:=32) j (p.val.testBit 1)).val)) ∧
    (0 ≤ field 32 j.val k.val 0 (actualErrors i) →
      ∀ p : Fin 8, GridAngle.actualBounds 32 (FineCells.sub (m:=32) i (p.val.testBit 0)).val
        (FineCells.sub (m:=32) j (p.val.testBit 1)).val (FineCells.sub (m:=32) k (p.val.testBit 2)).val
        (nodeRows (FineCells.sub (m:=32) i (p.val.testBit 0)) (FineCells.sub (m:=32) j (p.val.testBit 1)).val)) := by
  have marks := markedCorners i j k (by rw [recorded_eq]; exact h)
  constructor
  · intro p
    apply usedSupportNode
    have g := marks.1 p
    rw [support_eq] at g
    exact marked_node (n:=supportFlags) (a:=0) g
  · intro active p
    apply verified_node
    intro a
    have g := marks.2 (by rw [error_eq];exact active) p a
    exact marked_node (n:=angleMark) g

#print axioms available
end
end T20.RankAngles
