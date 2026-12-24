import T20.RankGrid.LinkedComplete
import T20.RankGrid.SupportComplete
import T20.RankGrid.MarksComplete

namespace T20.RankAngles
open RankVisit
noncomputable section
set_option exponentiation.threshold 1100
set_option maxHeartbeats 0
set_option maxRecDepth 75000
set_option Elab.async false

theorem recorded_eq : recordedCell = cellFlags := rfl
theorem node_eq : nodeRows = actual := rfl
theorem support_eq : supportMark = supportFlags := rfl
theorem error_eq : physicalError = actualErrors := rfl

theorem used_eq (i : Fin 129) (j : ℕ) :
    used i j = (angleMark i >>> (8*129*j)) &&& (2^(8*129)-1) := by
  fin_cases i <;> rfl

theorem active_node (i j k : Fin 129) (a : Fin 3)
    (h : (angleMark i).testBit (8*(j.val*129+k.val)+a.val)=true) :
    axisBit (used i j.val) k.val a.val=true := by
  rw [axisBit,used_eq,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight,decide_eq_true (by omega : 8*k.val+a.val<8*129),Bool.and_true]
  rw [show 8*129*j.val+(8*k.val+a.val)=8*(j.val*129+k.val)+a.val by ring]
  exact h

theorem verified_node (i j k : Fin 129)
    (h : ∀ a : Fin 3,(angleMark i).testBit (8*(j.val*129+k.val)+a.val)=true) :
    GridAngle.actualBounds 32 i j k (nodeRows i j.val) := by
  rw [node_eq]
  have one (a) := usedAngularBound i j k a (active_node i j k a (h a))
  exact ⟨one 0,one 1,one 2⟩

#print axioms verified_node
end
end T20.RankAngles
