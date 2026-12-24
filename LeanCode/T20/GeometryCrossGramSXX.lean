import T20.GeometryCrossSXX
import T20.SepBernBox
namespace T20.Bern.CrossSXX
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem cone_ok : ConeOK box negDet scale ⟨435,778⟩ ⟨-1000,778⟩ ⟨-1000,778⟩ := by unfold ConeOK; decide +kernel
theorem gram_valid : GramValid box slack ⟨435,778⟩ ⟨-1000,778⟩ ⟨-1000,778⟩ := Sign.on_gram certified cone_ok
#print axioms gram_valid
end T20.Bern.CrossSXX
