import T20.GeometryDegreeUpper
import T20.GeometryValLowResult
namespace T20.DegreeEvents
theorem contact_degree_range {Y : Config} (hy : minimizes Y) (i : Separation.Label) :
    4≤(neighbors Y i 0.425).card ∧ (neighbors Y i 0.425).card≤7 :=
  ⟨Valence.low_minimizer hy i,contact_degree_at_most_seven hy i⟩
#print axioms contact_degree_range
end T20.DegreeEvents
