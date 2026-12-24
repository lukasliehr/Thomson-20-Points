import T20.Rank.SharedProofs
import T20.RankGrid.AngularCellsComplete
namespace T20.Rank.Shares
open RankAngles Tile
noncomputable section

theorem grid128 : AngularChecks := usedAngularCell

def RankFiles := ∃ (S : FaceRoute.Layers) (D : Tables), D.Valid ∧ Cover S D

theorem all_prices (h : RankFiles) : ∀ r, RecordGoal r :=
  record_goals ⟨grid128,h⟩

#print axioms grid128
#print axioms all_prices
end
end T20.Rank.Shares
