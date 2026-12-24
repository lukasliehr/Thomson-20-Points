import T20.Rank.Stream0
import T20.Rank.Stream1
import T20.Rank.Stream2
import T20.Rank.Stream3
import T20.Rank.Stream4
import Mathlib.Tactic.FinCases
namespace T20.Rank
theorem accepted (f : Fin 5) (j : Nat) (hit : j < eventCount f) : sourceOK f j = true := by
  fin_cases f
  · exact archive0 _ hit
  · exact archive1 _ hit
  · exact archive2 _ hit
  · exact archive3 _ hit
  · exact archive4 _ hit
#print axioms accepted
end T20.Rank
