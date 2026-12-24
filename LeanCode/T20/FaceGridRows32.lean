import T20.FaceTileLayer32
import T20.FaceGridRows
import T20.Grid.N32Complete
namespace T20.FaceSparse
open FaceTile
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 50000
private theorem r00 : ∀ j : Fin 33, rowSlice 32 (nPlane32 0) j.val = GridAngle.row32 0 j.val := by decide +kernel
private theorem r01 : ∀ j : Fin 33, rowSlice 32 (nPlane32 1) j.val = GridAngle.row32 1 j.val := by decide +kernel
private theorem r02 : ∀ j : Fin 33, rowSlice 32 (nPlane32 2) j.val = GridAngle.row32 2 j.val := by decide +kernel
private theorem r03 : ∀ j : Fin 33, rowSlice 32 (nPlane32 3) j.val = GridAngle.row32 3 j.val := by decide +kernel
private theorem r04 : ∀ j : Fin 33, rowSlice 32 (nPlane32 4) j.val = GridAngle.row32 4 j.val := by decide +kernel
private theorem r05 : ∀ j : Fin 33, rowSlice 32 (nPlane32 5) j.val = GridAngle.row32 5 j.val := by decide +kernel
private theorem r06 : ∀ j : Fin 33, rowSlice 32 (nPlane32 6) j.val = GridAngle.row32 6 j.val := by decide +kernel
private theorem r07 : ∀ j : Fin 33, rowSlice 32 (nPlane32 7) j.val = GridAngle.row32 7 j.val := by decide +kernel
private theorem r08 : ∀ j : Fin 33, rowSlice 32 (nPlane32 8) j.val = GridAngle.row32 8 j.val := by decide +kernel
private theorem r09 : ∀ j : Fin 33, rowSlice 32 (nPlane32 9) j.val = GridAngle.row32 9 j.val := by decide +kernel
private theorem r10 : ∀ j : Fin 33, rowSlice 32 (nPlane32 10) j.val = GridAngle.row32 10 j.val := by decide +kernel
private theorem r11 : ∀ j : Fin 33, rowSlice 32 (nPlane32 11) j.val = GridAngle.row32 11 j.val := by decide +kernel
private theorem r12 : ∀ j : Fin 33, rowSlice 32 (nPlane32 12) j.val = GridAngle.row32 12 j.val := by decide +kernel
private theorem r13 : ∀ j : Fin 33, rowSlice 32 (nPlane32 13) j.val = GridAngle.row32 13 j.val := by decide +kernel
private theorem r14 : ∀ j : Fin 33, rowSlice 32 (nPlane32 14) j.val = GridAngle.row32 14 j.val := by decide +kernel
private theorem r15 : ∀ j : Fin 33, rowSlice 32 (nPlane32 15) j.val = GridAngle.row32 15 j.val := by decide +kernel
private theorem r16 : ∀ j : Fin 33, rowSlice 32 (nPlane32 16) j.val = GridAngle.row32 16 j.val := by decide +kernel
private theorem r17 : ∀ j : Fin 33, rowSlice 32 (nPlane32 17) j.val = GridAngle.row32 17 j.val := by decide +kernel
private theorem r18 : ∀ j : Fin 33, rowSlice 32 (nPlane32 18) j.val = GridAngle.row32 18 j.val := by decide +kernel
private theorem r19 : ∀ j : Fin 33, rowSlice 32 (nPlane32 19) j.val = GridAngle.row32 19 j.val := by decide +kernel
private theorem r20 : ∀ j : Fin 33, rowSlice 32 (nPlane32 20) j.val = GridAngle.row32 20 j.val := by decide +kernel
private theorem r21 : ∀ j : Fin 33, rowSlice 32 (nPlane32 21) j.val = GridAngle.row32 21 j.val := by decide +kernel
private theorem r22 : ∀ j : Fin 33, rowSlice 32 (nPlane32 22) j.val = GridAngle.row32 22 j.val := by decide +kernel
private theorem r23 : ∀ j : Fin 33, rowSlice 32 (nPlane32 23) j.val = GridAngle.row32 23 j.val := by decide +kernel
private theorem r24 : ∀ j : Fin 33, rowSlice 32 (nPlane32 24) j.val = GridAngle.row32 24 j.val := by decide +kernel
private theorem r25 : ∀ j : Fin 33, rowSlice 32 (nPlane32 25) j.val = GridAngle.row32 25 j.val := by decide +kernel
private theorem r26 : ∀ j : Fin 33, rowSlice 32 (nPlane32 26) j.val = GridAngle.row32 26 j.val := by decide +kernel
private theorem r27 : ∀ j : Fin 33, rowSlice 32 (nPlane32 27) j.val = GridAngle.row32 27 j.val := by decide +kernel
private theorem r28 : ∀ j : Fin 33, rowSlice 32 (nPlane32 28) j.val = GridAngle.row32 28 j.val := by decide +kernel
private theorem r29 : ∀ j : Fin 33, rowSlice 32 (nPlane32 29) j.val = GridAngle.row32 29 j.val := by decide +kernel
private theorem r30 : ∀ j : Fin 33, rowSlice 32 (nPlane32 30) j.val = GridAngle.row32 30 j.val := by decide +kernel
private theorem r31 : ∀ j : Fin 33, rowSlice 32 (nPlane32 31) j.val = GridAngle.row32 31 j.val := by decide +kernel
private theorem r32 : ∀ j : Fin 33, rowSlice 32 (nPlane32 32) j.val = GridAngle.row32 32 j.val := by decide +kernel
theorem rows32 : RowBinding nPlane32 GridAngle.row32 := by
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
  · exact r17
  · exact r18
  · exact r19
  · exact r20
  · exact r21
  · exact r22
  · exact r23
  · exact r24
  · exact r25
  · exact r26
  · exact r27
  · exact r28
  · exact r29
  · exact r30
  · exact r31
  · exact r32
#print axioms rows32
end
end T20.FaceSparse
