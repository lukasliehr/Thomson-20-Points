import T20.GeometryHullDegreeT3
import T20.V16.Gram
namespace T20.Bern.HullDegreeT3
set_option maxHeartbeats 0
set_option maxRecDepth 90000
theorem cone_ok : V16.ConeOK box negDet scale ⟨2736,7780⟩ ⟨2736,7780⟩ ⟨2736,7780⟩ := by unfold V16.ConeOK;decide +kernel
theorem gram_valid : V16.GramValid box slack ⟨2736,7780⟩ ⟨2736,7780⟩ ⟨2736,7780⟩ := V16.Sign.on_gram certified cone_ok
#print axioms gram_valid
end T20.Bern.HullDegreeT3
