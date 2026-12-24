import T20.Independent12.MinimumArchive
import T20.Independent12.CompletedMinimum18
import T20.Independent12.CompletedMinimum19

namespace T20
open PackedCensus
noncomputable section
theorem preferred_census : SphereCensus :=
  MinimumInputs.checked ⟨completeMinimum18,completeMinimum19⟩
#print axioms preferred_census
end
end T20
