import T20.Rank.BandAll
import T20.Rank.LocalPrices
import T20.GeometryPoleTwoResult
import T20.Chamber.Exclusion
import T20.OctaComplete
import T20.TerminalRemainder
namespace T20
open CaseGeometry TerminalDomain
noncomputable section

structure TerminalPriceProofs : Prop where
  reference : ∀ Y : Config, admissible Y → stationary Y → Hull mask0 Y → lowEnergy Y → ReferencePrices Y
  chamberCuts : ∀ r : Chamber.Row, Chamber.CutComparisons r
  chamberLast : ∀ r : Chamber.Row, Chamber.LastComparison r
  rank : Rank.LocalPrices

theorem TerminalPriceProofs.toRemainder (h : TerminalPriceProofs) : TerminalRemainder :=
  ⟨h.reference,
    fun _ => Chamber.excluded 0 (h.chamberCuts 0) (h.chamberLast 0),
    fun _ => Chamber.excluded 1 (h.chamberCuts 1) (h.chamberLast 1),
    (Rank.original_tree_exclusions (Rank.of_local_prices Valence.twoValid Rank.Bands.all_entries h.rank)).1,(Rank.original_tree_exclusions (Rank.of_local_prices Valence.twoValid Rank.Bands.all_entries h.rank)).2,
    fun _ hy _ hull _ => Octa.factors_of_balance hy hull (Octa.balance_of_finite Octa.finite_checks hy)⟩
#print axioms TerminalPriceProofs.toRemainder
end
end T20
