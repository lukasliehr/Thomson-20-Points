import T20.GeometryFanEightT1
import T20.SpokeCone
namespace T20.Bern.FanEightT1
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem cone_ok : SpokeCone.ConeOK box negDet scale ⟨2736,7780⟩ ⟨-10000,4550⟩ ⟨-10000,7780⟩ := by unfold SpokeCone.ConeOK; decide +kernel
theorem gram_valid : SpokeCone.GramValid box slack ⟨2736,7780⟩ ⟨-10000,4550⟩ ⟨-10000,7780⟩ := SpokeCone.on_gram certified cone_ok
#print axioms gram_valid
end T20.Bern.FanEightT1
