import T20.RefPrice.Fast
import T20.RefPrice.Map11
import T20.RefPrice.Edges11
import T20.RefPrice.Blocks11S045

namespace T20.ReferenceStage.Price.Book11
open T20.ReferenceStage.Price.SOS T20.Chamber.Price
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false
theorem paid66 : QuickTriple book model products charges 66 :=
  ⟨⟨![0,1,2],source11T47.toList⟩,10,640,by decide +kernel⟩

#print axioms paid66
end T20.ReferenceStage.Price.Book11
