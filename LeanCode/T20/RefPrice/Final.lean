import T20.RefPrice.Accounting
import T20.HullGlobalAssembly
namespace T20.ReferenceStage.Price
open TerminalDomain Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

theorem all_prices (proofs : ∀ t, Witness t) {Y : Config} (hy : admissible Y) (h : Hull mask0 Y) :
    ReferencePrices Y := by
  constructor
  · intro r box
    have p := priced (proofs (.mark r)) hy h box
    change (fee (.mark r):ℝ) + bonus (.mark r) (Y ∘ sourcePerm) ≤ energy Y
    exact p.trans (add_le_of_nonpos_right (bonus_adjusted _ _))
  · intro box
    have p := priced (proofs .coarse) hy h box
    norm_num [bonus,fee,correction,scaleQ,extras] at p ⊢
    exact p
  · intro box
    have p := priced (proofs .fine) hy h box
    norm_num [bonus,fee,correction,scaleQ,extras] at p ⊢
    exact p

#print axioms all_prices
end
end T20.ReferenceStage.Price
