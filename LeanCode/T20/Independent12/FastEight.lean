import T20.Independent12.EightReduction
import T20.Independent12.FastFan

noncomputable section
namespace T20.Bern.FanEightT0.Fresh
set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem cone : SpokeCone.ConeOK box negDet scale ⟨2736,7780⟩ ⟨2736,7780⟩ ⟨-10000,4550⟩ := by
  unfold SpokeCone.ConeOK
  decide +kernel
end T20.Bern.FanEightT0.Fresh

namespace T20.Spoke.EightAssembly
open T20.Bern.FanEightT0

theorem fastGram : LastGram := Bern.SpokeCone.on_gram Fresh.certified Fresh.cone
theorem fastTensors : Tensors eight 8 0.455 eightCount eightAngle := tensors fastGram
theorem fastComparison : CaseGeometry.ValenceComparisons := comparison fastGram

#print axioms fastGram
#print axioms fastTensors
#print axioms fastComparison
end T20.Spoke.EightAssembly
