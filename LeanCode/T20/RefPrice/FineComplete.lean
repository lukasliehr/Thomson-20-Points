import T20.RefPrice.Prices12
import T20.RefPrice.Triples12

namespace T20.ReferenceStage.Price
open TerminalDomain CaseGeometry ReferenceHull
noncomputable section
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option Elab.async false

theorem fine_proof : Witness .fine :=
  objective Book12.rangeOK Book12.valid (Book12.paid Book12.model Book12.traceChecked)
    Book12.pairOK (noEdges .fine Book12.book) Book12.triplesOK

theorem fine_comparison {Y : Config} (hy : admissible Y) (h : Hull mask0 Y)
    (b : InBox r8cBounds (Y ∘ sourcePerm)) :
    150.881568327600213190 ≤ energy Y + pairCorrection r8cExtra (Y ∘ sourcePerm) := by
  have p := priced fine_proof hy h b
  norm_num [bonus,fee,correction,scaleQ,extras] at p ⊢
  exact p

#print axioms fine_proof
#print axioms fine_comparison
end
end T20.ReferenceStage.Price
