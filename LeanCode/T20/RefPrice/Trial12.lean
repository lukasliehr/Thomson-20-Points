import T20.RefPrice.TripleProof
import T20.RefPrice.Map12
import T20.RefPrice.Book12
import T20.RefPrice.Blocks12S000

namespace T20.ReferenceStage.Price.Book12
open T20.ReferenceStage.Price.SOS T20.Chamber.Price
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false

theorem costOK : ledger .fine book model := paid model traceChecked
theorem exact0 : shortTest products model book .fine 0 22 1792 = true := by decide +kernel
#print axioms exact0

theorem trio0 : CheckedTriple book model products zeroEdge 0 :=
  ⟨⟨![0,1,2],source12T0.toList⟩,10,512,by decide +kernel⟩
#print axioms trio0
#print axioms costOK
end T20.ReferenceStage.Price.Book12
