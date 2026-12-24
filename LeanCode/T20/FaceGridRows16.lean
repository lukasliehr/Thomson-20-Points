import T20.FaceTileLayer16
import T20.FaceGridRows
import T20.Grid.N16Complete
namespace T20.FaceSparse
open FaceTile
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 50000
private theorem r00 : ∀ j : Fin 17, rowSlice 16 (nPlane16 0) j.val = GridAngle.row16 0 j.val := by decide +kernel
private theorem r01 : ∀ j : Fin 17, rowSlice 16 (nPlane16 1) j.val = GridAngle.row16 1 j.val := by decide +kernel
private theorem r02 : ∀ j : Fin 17, rowSlice 16 (nPlane16 2) j.val = GridAngle.row16 2 j.val := by decide +kernel
private theorem r03 : ∀ j : Fin 17, rowSlice 16 (nPlane16 3) j.val = GridAngle.row16 3 j.val := by decide +kernel
private theorem r04 : ∀ j : Fin 17, rowSlice 16 (nPlane16 4) j.val = GridAngle.row16 4 j.val := by decide +kernel
private theorem r05 : ∀ j : Fin 17, rowSlice 16 (nPlane16 5) j.val = GridAngle.row16 5 j.val := by decide +kernel
private theorem r06 : ∀ j : Fin 17, rowSlice 16 (nPlane16 6) j.val = GridAngle.row16 6 j.val := by decide +kernel
private theorem r07 : ∀ j : Fin 17, rowSlice 16 (nPlane16 7) j.val = GridAngle.row16 7 j.val := by decide +kernel
private theorem r08 : ∀ j : Fin 17, rowSlice 16 (nPlane16 8) j.val = GridAngle.row16 8 j.val := by decide +kernel
private theorem r09 : ∀ j : Fin 17, rowSlice 16 (nPlane16 9) j.val = GridAngle.row16 9 j.val := by decide +kernel
private theorem r10 : ∀ j : Fin 17, rowSlice 16 (nPlane16 10) j.val = GridAngle.row16 10 j.val := by decide +kernel
private theorem r11 : ∀ j : Fin 17, rowSlice 16 (nPlane16 11) j.val = GridAngle.row16 11 j.val := by decide +kernel
private theorem r12 : ∀ j : Fin 17, rowSlice 16 (nPlane16 12) j.val = GridAngle.row16 12 j.val := by decide +kernel
private theorem r13 : ∀ j : Fin 17, rowSlice 16 (nPlane16 13) j.val = GridAngle.row16 13 j.val := by decide +kernel
private theorem r14 : ∀ j : Fin 17, rowSlice 16 (nPlane16 14) j.val = GridAngle.row16 14 j.val := by decide +kernel
private theorem r15 : ∀ j : Fin 17, rowSlice 16 (nPlane16 15) j.val = GridAngle.row16 15 j.val := by decide +kernel
private theorem r16 : ∀ j : Fin 17, rowSlice 16 (nPlane16 16) j.val = GridAngle.row16 16 j.val := by decide +kernel
theorem rows16 : RowBinding nPlane16 GridAngle.row16 := by
  intro i;fin_cases i
  · exact r00
  · exact r01
  · exact r02
  · exact r03
  · exact r04
  · exact r05
  · exact r06
  · exact r07
  · exact r08
  · exact r09
  · exact r10
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
#print axioms rows16
end
end T20.FaceSparse
