import T20.CensusIncidenceLayer
import T20.CensusThinBridge
import T20.CensusThinTableProof17
import T20.CensusThinTableProof18
import T20.CensusThinTableProof19
namespace T20.PackedCensus.Thin
theorem centersAgree : Thin.centers = Restriction.masks := by
  funext n h
  simp only [Thin.centers,Restriction.masks,centers17Agree,centers18Agree,centers19Agree]
theorem patternsAgree : Thin.patterns = Profile.patterns := by
  funext n h d
  simp only [Thin.patterns,Profile.patterns,tree17Agree,tree18Agree,tree19Agree]
theorem certified {src dst count n base size bounds bytes} (hn : n<20)
    (ok : block src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) := by
  have real : incidenceBlock src dst count n base size bounds bytes = true := by
    change Thin.replay Thin.patterns Thin.centers src dst count n base size bounds bytes=true at ok
    rw [replay_eq,patternsAgree,centersAgree] at ok
    exact ok
  exact Span.incidence hn real
#print axioms certified
end T20.PackedCensus.Thin
