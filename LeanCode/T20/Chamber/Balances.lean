import T20.Chamber.Prices0
import T20.Chamber.Prices1
namespace T20.Chamber.Price
noncomputable section

structure Balances : Prop where
  first : book0.Balance 0
  second : book1.Balance 1

theorem Balances.finish (h : Balances) (r : Row) : LastComparison r := by
  fin_cases r
  · exact final0 h.first
  · exact final1 h.second

#print axioms Balances.finish
end
end T20.Chamber.Price
