import T20.FaceTileLayer64
import T20.FaceGridRows
import T20.Grid.N64Complete
namespace T20.FaceSparse
open FaceTile
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 50000
private theorem r00 : ∀ j : Fin 65, rowSlice 64 (nPlane64 0) j.val = GridAngle.row64 0 j.val := by decide +kernel
private theorem r01 : ∀ j : Fin 65, rowSlice 64 (nPlane64 1) j.val = GridAngle.row64 1 j.val := by decide +kernel
private theorem r02 : ∀ j : Fin 65, rowSlice 64 (nPlane64 2) j.val = GridAngle.row64 2 j.val := by decide +kernel
private theorem r03 : ∀ j : Fin 65, rowSlice 64 (nPlane64 3) j.val = GridAngle.row64 3 j.val := by decide +kernel
private theorem r04 : ∀ j : Fin 65, rowSlice 64 (nPlane64 4) j.val = GridAngle.row64 4 j.val := by decide +kernel
private theorem r05 : ∀ j : Fin 65, rowSlice 64 (nPlane64 5) j.val = GridAngle.row64 5 j.val := by decide +kernel
private theorem r06 : ∀ j : Fin 65, rowSlice 64 (nPlane64 6) j.val = GridAngle.row64 6 j.val := by decide +kernel
private theorem r07 : ∀ j : Fin 65, rowSlice 64 (nPlane64 7) j.val = GridAngle.row64 7 j.val := by decide +kernel
private theorem r08 : ∀ j : Fin 65, rowSlice 64 (nPlane64 8) j.val = GridAngle.row64 8 j.val := by decide +kernel
private theorem r09 : ∀ j : Fin 65, rowSlice 64 (nPlane64 9) j.val = GridAngle.row64 9 j.val := by decide +kernel
private theorem r10 : ∀ j : Fin 65, rowSlice 64 (nPlane64 10) j.val = GridAngle.row64 10 j.val := by decide +kernel
private theorem r11 : ∀ j : Fin 65, rowSlice 64 (nPlane64 11) j.val = GridAngle.row64 11 j.val := by decide +kernel
private theorem r12 : ∀ j : Fin 65, rowSlice 64 (nPlane64 12) j.val = GridAngle.row64 12 j.val := by decide +kernel
private theorem r13 : ∀ j : Fin 65, rowSlice 64 (nPlane64 13) j.val = GridAngle.row64 13 j.val := by decide +kernel
private theorem r14 : ∀ j : Fin 65, rowSlice 64 (nPlane64 14) j.val = GridAngle.row64 14 j.val := by decide +kernel
private theorem r15 : ∀ j : Fin 65, rowSlice 64 (nPlane64 15) j.val = GridAngle.row64 15 j.val := by decide +kernel
private theorem r16 : ∀ j : Fin 65, rowSlice 64 (nPlane64 16) j.val = GridAngle.row64 16 j.val := by decide +kernel
private theorem r17 : ∀ j : Fin 65, rowSlice 64 (nPlane64 17) j.val = GridAngle.row64 17 j.val := by decide +kernel
private theorem r18 : ∀ j : Fin 65, rowSlice 64 (nPlane64 18) j.val = GridAngle.row64 18 j.val := by decide +kernel
private theorem r19 : ∀ j : Fin 65, rowSlice 64 (nPlane64 19) j.val = GridAngle.row64 19 j.val := by decide +kernel
private theorem r20 : ∀ j : Fin 65, rowSlice 64 (nPlane64 20) j.val = GridAngle.row64 20 j.val := by decide +kernel
private theorem r21 : ∀ j : Fin 65, rowSlice 64 (nPlane64 21) j.val = GridAngle.row64 21 j.val := by decide +kernel
private theorem r22 : ∀ j : Fin 65, rowSlice 64 (nPlane64 22) j.val = GridAngle.row64 22 j.val := by decide +kernel
private theorem r23 : ∀ j : Fin 65, rowSlice 64 (nPlane64 23) j.val = GridAngle.row64 23 j.val := by decide +kernel
private theorem r24 : ∀ j : Fin 65, rowSlice 64 (nPlane64 24) j.val = GridAngle.row64 24 j.val := by decide +kernel
private theorem r25 : ∀ j : Fin 65, rowSlice 64 (nPlane64 25) j.val = GridAngle.row64 25 j.val := by decide +kernel
private theorem r26 : ∀ j : Fin 65, rowSlice 64 (nPlane64 26) j.val = GridAngle.row64 26 j.val := by decide +kernel
private theorem r27 : ∀ j : Fin 65, rowSlice 64 (nPlane64 27) j.val = GridAngle.row64 27 j.val := by decide +kernel
private theorem r28 : ∀ j : Fin 65, rowSlice 64 (nPlane64 28) j.val = GridAngle.row64 28 j.val := by decide +kernel
private theorem r29 : ∀ j : Fin 65, rowSlice 64 (nPlane64 29) j.val = GridAngle.row64 29 j.val := by decide +kernel
private theorem r30 : ∀ j : Fin 65, rowSlice 64 (nPlane64 30) j.val = GridAngle.row64 30 j.val := by decide +kernel
private theorem r31 : ∀ j : Fin 65, rowSlice 64 (nPlane64 31) j.val = GridAngle.row64 31 j.val := by decide +kernel
private theorem r32 : ∀ j : Fin 65, rowSlice 64 (nPlane64 32) j.val = GridAngle.row64 32 j.val := by decide +kernel
private theorem r33 : ∀ j : Fin 65, rowSlice 64 (nPlane64 33) j.val = GridAngle.row64 33 j.val := by decide +kernel
private theorem r34 : ∀ j : Fin 65, rowSlice 64 (nPlane64 34) j.val = GridAngle.row64 34 j.val := by decide +kernel
private theorem r35 : ∀ j : Fin 65, rowSlice 64 (nPlane64 35) j.val = GridAngle.row64 35 j.val := by decide +kernel
private theorem r36 : ∀ j : Fin 65, rowSlice 64 (nPlane64 36) j.val = GridAngle.row64 36 j.val := by decide +kernel
private theorem r37 : ∀ j : Fin 65, rowSlice 64 (nPlane64 37) j.val = GridAngle.row64 37 j.val := by decide +kernel
private theorem r38 : ∀ j : Fin 65, rowSlice 64 (nPlane64 38) j.val = GridAngle.row64 38 j.val := by decide +kernel
private theorem r39 : ∀ j : Fin 65, rowSlice 64 (nPlane64 39) j.val = GridAngle.row64 39 j.val := by decide +kernel
private theorem r40 : ∀ j : Fin 65, rowSlice 64 (nPlane64 40) j.val = GridAngle.row64 40 j.val := by decide +kernel
private theorem r41 : ∀ j : Fin 65, rowSlice 64 (nPlane64 41) j.val = GridAngle.row64 41 j.val := by decide +kernel
private theorem r42 : ∀ j : Fin 65, rowSlice 64 (nPlane64 42) j.val = GridAngle.row64 42 j.val := by decide +kernel
private theorem r43 : ∀ j : Fin 65, rowSlice 64 (nPlane64 43) j.val = GridAngle.row64 43 j.val := by decide +kernel
private theorem r44 : ∀ j : Fin 65, rowSlice 64 (nPlane64 44) j.val = GridAngle.row64 44 j.val := by decide +kernel
private theorem r45 : ∀ j : Fin 65, rowSlice 64 (nPlane64 45) j.val = GridAngle.row64 45 j.val := by decide +kernel
private theorem r46 : ∀ j : Fin 65, rowSlice 64 (nPlane64 46) j.val = GridAngle.row64 46 j.val := by decide +kernel
private theorem r47 : ∀ j : Fin 65, rowSlice 64 (nPlane64 47) j.val = GridAngle.row64 47 j.val := by decide +kernel
private theorem r48 : ∀ j : Fin 65, rowSlice 64 (nPlane64 48) j.val = GridAngle.row64 48 j.val := by decide +kernel
private theorem r49 : ∀ j : Fin 65, rowSlice 64 (nPlane64 49) j.val = GridAngle.row64 49 j.val := by decide +kernel
private theorem r50 : ∀ j : Fin 65, rowSlice 64 (nPlane64 50) j.val = GridAngle.row64 50 j.val := by decide +kernel
private theorem r51 : ∀ j : Fin 65, rowSlice 64 (nPlane64 51) j.val = GridAngle.row64 51 j.val := by decide +kernel
private theorem r52 : ∀ j : Fin 65, rowSlice 64 (nPlane64 52) j.val = GridAngle.row64 52 j.val := by decide +kernel
private theorem r53 : ∀ j : Fin 65, rowSlice 64 (nPlane64 53) j.val = GridAngle.row64 53 j.val := by decide +kernel
private theorem r54 : ∀ j : Fin 65, rowSlice 64 (nPlane64 54) j.val = GridAngle.row64 54 j.val := by decide +kernel
private theorem r55 : ∀ j : Fin 65, rowSlice 64 (nPlane64 55) j.val = GridAngle.row64 55 j.val := by decide +kernel
private theorem r56 : ∀ j : Fin 65, rowSlice 64 (nPlane64 56) j.val = GridAngle.row64 56 j.val := by decide +kernel
private theorem r57 : ∀ j : Fin 65, rowSlice 64 (nPlane64 57) j.val = GridAngle.row64 57 j.val := by decide +kernel
private theorem r58 : ∀ j : Fin 65, rowSlice 64 (nPlane64 58) j.val = GridAngle.row64 58 j.val := by decide +kernel
private theorem r59 : ∀ j : Fin 65, rowSlice 64 (nPlane64 59) j.val = GridAngle.row64 59 j.val := by decide +kernel
private theorem r60 : ∀ j : Fin 65, rowSlice 64 (nPlane64 60) j.val = GridAngle.row64 60 j.val := by decide +kernel
private theorem r61 : ∀ j : Fin 65, rowSlice 64 (nPlane64 61) j.val = GridAngle.row64 61 j.val := by decide +kernel
private theorem r62 : ∀ j : Fin 65, rowSlice 64 (nPlane64 62) j.val = GridAngle.row64 62 j.val := by decide +kernel
private theorem r63 : ∀ j : Fin 65, rowSlice 64 (nPlane64 63) j.val = GridAngle.row64 63 j.val := by decide +kernel
private theorem r64 : ∀ j : Fin 65, rowSlice 64 (nPlane64 64) j.val = GridAngle.row64 64 j.val := by decide +kernel
theorem rows64 : RowBinding nPlane64 GridAngle.row64 := by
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
  · exact r33
  · exact r34
  · exact r35
  · exact r36
  · exact r37
  · exact r38
  · exact r39
  · exact r40
  · exact r41
  · exact r42
  · exact r43
  · exact r44
  · exact r45
  · exact r46
  · exact r47
  · exact r48
  · exact r49
  · exact r50
  · exact r51
  · exact r52
  · exact r53
  · exact r54
  · exact r55
  · exact r56
  · exact r57
  · exact r58
  · exact r59
  · exact r60
  · exact r61
  · exact r62
  · exact r63
  · exact r64
#print axioms rows64
end
end T20.FaceSparse
