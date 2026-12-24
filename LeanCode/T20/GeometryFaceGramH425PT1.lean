import T20.GeometryFaceH425PT1
import T20.SepBernBox
namespace T20.Bern.FaceH425PT1
set_option maxHeartbeats 0
set_option maxRecDepth 32000
theorem cone_ok : ConeOK box negDet scale ⟨-1000,425⟩ ⟨-1000,425⟩ ⟨425,778⟩ := by unfold ConeOK; decide +kernel
theorem gram_valid : GramValid box slack ⟨-1000,425⟩ ⟨-1000,425⟩ ⟨425,778⟩ := Sign.on_gram certified cone_ok
#print axioms gram_valid
end T20.Bern.FaceH425PT1
