import T20.RefPrice.Prices00
import T20.RefPrice.Triples00
namespace T20.ReferenceStage.Price
open TerminalDomain CaseGeometry ReferenceHull
noncomputable section
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option Elab.async false

theorem marked_proof : Witness (.mark 0) :=
  short_objective Book0.rangeOK Book0.valid (Book0.paid Book0.model Book0.traceChecked)
    Book0.pairOK Book0.positive Book0.triplesOK

theorem marked_comparison {Y : Config} (hy : admissible Y) (h : Hull mask0 Y)
    (b : InBox (boxes (stage 0)) (Y ∘ sourcePerm)) :
    markedBasePrice 0 (Y ∘ sourcePerm) ≤ energy Y := by
  have lower := priced marked_proof hy h b
  exact lower.trans (add_le_of_nonpos_right (bonus_adjusted _ _))

#print axioms marked_proof
#print axioms marked_comparison
end
end T20.ReferenceStage.Price
