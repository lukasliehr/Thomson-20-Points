import T20.GlobalCases
import T20.FaceLeaf0Excluded
namespace T20
noncomputable section

def firstFacePosition : CensusPosition :=
  ⟨Routing.addressed000,List.mem_of_getElem? (show Routing.addressed[0]?=some Routing.addressed000 from rfl),
    0,by decide +kernel⟩
theorem firstFacePosition_index : firstFacePosition.b.block.first+firstFacePosition.i=0 := by rfl
theorem firstFacePosition_route : firstFacePosition.route=1 := by decide +kernel
theorem firstFacePosition_mask : firstFacePosition.mask=FaceLeaf0.mask := by rfl
theorem firstFacePosition_excluded (Y : Config) (hy : admissible Y) (h : CaseGeometry.Hull firstFacePosition.mask Y) :
    (150881568334:ℝ)/10^9 < energy Y := FaceLeaf0.excluded Y hy h
#print axioms firstFacePosition_excluded
end
end T20
