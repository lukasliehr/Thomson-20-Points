import T20.FaceSparseTables
import T20.FaceGridModel8
import T20.FaceGridModel16
import T20.FaceGridModel32
import T20.FaceGridModel64
import T20.FacePanelMapBound8
import T20.FacePanelMapBound16
import T20.FacePanelMapBound32
import T20.FacePanelMapBound64
import T20.FaceLive8
import T20.FaceLive16
import T20.FaceLive32
import T20.FaceLive64
namespace T20.FaceSparse
theorem bank_proofs : BankProofs := by
  constructor
  · intro v
    fin_cases v
    · exact model8
    · exact model16
    · exact model32
    · exact model64
  · intro v x k
    fin_cases v
    · exact panels8_bound x k
    · exact panels16_bound x k
    · exact panels32_bound x k
    · exact panels64_bound x k
  · intro v x y z
    fin_cases v
    · exact FacePlan.live8 x y z
    · exact FacePlan.live16 x y z
    · exact FacePlan.live32 x y z
    · exact FacePlan.live64 x y z
#print axioms bank_proofs
end T20.FaceSparse
