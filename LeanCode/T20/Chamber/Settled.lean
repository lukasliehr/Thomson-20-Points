import T20.Chamber.Pairs0
import T20.Chamber.Pairs1
import T20.Chamber.Triples0
import T20.Chamber.Triples1

namespace T20.Chamber.Price
noncomputable section
theorem closed : LocalChecks := ⟨Source0.checkedPairs,Source1.checkedPairs,
  Source0.checkedTriples,Source1.checkedTriples⟩

theorem final_prices (r : Row) : LastComparison r := closed.finish.finish r

#print axioms closed
#print axioms final_prices
end
end T20.Chamber.Price
