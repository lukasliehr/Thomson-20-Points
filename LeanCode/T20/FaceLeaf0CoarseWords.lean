import T20.FaceLeaf0CoarseDihedral
namespace T20.FaceLeaf0
set_option maxHeartbeats 0
set_option maxRecDepth 50000
private theorem cw0 : coarseCosWords 0 := by unfold coarseCosWords; decide +kernel
private theorem cw1 : coarseCosWords 1 := by unfold coarseCosWords; decide +kernel
private theorem cw2 : coarseCosWords 2 := by unfold coarseCosWords; decide +kernel
private theorem cw3 : coarseCosWords 3 := by unfold coarseCosWords; decide +kernel
private theorem cw4 : coarseCosWords 4 := by unfold coarseCosWords; decide +kernel
private theorem cw5 : coarseCosWords 5 := by unfold coarseCosWords; decide +kernel
private theorem cw6 : coarseCosWords 6 := by unfold coarseCosWords; decide +kernel
private theorem cw7 : coarseCosWords 7 := by unfold coarseCosWords; decide +kernel
theorem coarseCos (x : Fin 8) : coarseCosWords x := by
  fin_cases x
  · exact cw0
  · exact cw1
  · exact cw2
  · exact cw3
  · exact cw4
  · exact cw5
  · exact cw6
  · exact cw7
#print axioms coarseCos
end T20.FaceLeaf0
