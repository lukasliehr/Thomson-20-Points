import T20.GeometryCrossDXX
import T20.SepBernBox
namespace T20.Bern.CrossDXX
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem cone_ok : ConeOK box negDet scale ⟨425,700⟩ ⟨-1000,778⟩ ⟨-1000,778⟩ := by unfold ConeOK; decide +kernel
theorem gram_valid : GramValid box slack ⟨425,700⟩ ⟨-1000,778⟩ ⟨-1000,778⟩ := Sign.on_gram certified cone_ok
#print axioms gram_valid
end T20.Bern.CrossDXX
