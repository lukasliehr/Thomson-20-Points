import T20.Rank.AngularDone
import T20.Dihedral128.Verified
namespace T20.Rank.Shares
open T20.Dihedral128 Tile
noncomputable section

def physical128 : Tables := ⟨nodeData,nodeMask,cellData,cellMask⟩

theorem physical128_ok : physical128.Valid := ⟨nodeOK,cellOK⟩

/-- Remaining work consists of covering the labelled bins with integer line
and corner certificates. Both high-resolution tables are already proved. -/
def Remaining := ∃ S : FaceRoute.Layers, Cover S physical128

theorem verified_prices (checks : Remaining) : ∀ r, RecordGoal r := by
  obtain ⟨layers,valid⟩ := checks
  exact all_prices ⟨layers,physical128,physical128_ok,valid⟩

#print axioms physical128_ok
#print axioms verified_prices
end
end T20.Rank.Shares
