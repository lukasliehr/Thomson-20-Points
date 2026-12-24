import T20.FaceLeaf0FineSource
namespace T20.FaceLeaf0
set_option maxHeartbeats 0
set_option maxRecDepth 50000
private theorem r00 : rowAgreement 0 := by unfold rowAgreement; decide +kernel
private theorem r01 : rowAgreement 1 := by unfold rowAgreement; decide +kernel
private theorem r02 : rowAgreement 2 := by unfold rowAgreement; decide +kernel
private theorem r03 : rowAgreement 3 := by unfold rowAgreement; decide +kernel
private theorem r04 : rowAgreement 4 := by unfold rowAgreement; decide +kernel
private theorem r05 : rowAgreement 5 := by unfold rowAgreement; decide +kernel
private theorem r06 : rowAgreement 6 := by unfold rowAgreement; decide +kernel
private theorem r07 : rowAgreement 7 := by unfold rowAgreement; decide +kernel
private theorem r08 : rowAgreement 8 := by unfold rowAgreement; decide +kernel
private theorem r09 : rowAgreement 9 := by unfold rowAgreement; decide +kernel
private theorem r10 : rowAgreement 10 := by unfold rowAgreement; decide +kernel
private theorem r11 : rowAgreement 11 := by unfold rowAgreement; decide +kernel
private theorem r12 : rowAgreement 12 := by unfold rowAgreement; decide +kernel
private theorem r13 : rowAgreement 13 := by unfold rowAgreement; decide +kernel
private theorem r14 : rowAgreement 14 := by unfold rowAgreement; decide +kernel
private theorem r15 : rowAgreement 15 := by unfold rowAgreement; decide +kernel
private theorem r16 : rowAgreement 16 := by unfold rowAgreement; decide +kernel
theorem agreement16 (i : Fin 17) : rowAgreement i := by
  fin_cases i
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
#print axioms agreement16
end T20.FaceLeaf0
