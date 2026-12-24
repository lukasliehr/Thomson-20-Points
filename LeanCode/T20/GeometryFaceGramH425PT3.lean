import T20.GeometryFaceH425PT3
import T20.SepBernBox
namespace T20.Bern.FaceH425PT3
set_option maxHeartbeats 0
set_option maxRecDepth 32000
theorem cone_ok : ConeOK box negDet scale ⟨425,778⟩ ⟨425,778⟩ ⟨425,778⟩ := by unfold ConeOK; decide +kernel
theorem gram_valid : GramValid box slack ⟨425,778⟩ ⟨425,778⟩ ⟨425,778⟩ := Sign.on_gram certified cone_ok
#print axioms gram_valid
end T20.Bern.FaceH425PT3
