import T20.CensusIncidenceRow
import T20.CensusBudgetLayer
import T20.CensusPatterns
namespace T20.PackedCensus
noncomputable def incidenceBlock := Incidence.replay Profile.patterns Restriction.masks
theorem Span.incidence {src dst count n base size bounds bytes} (hn : n<20)
    (ok : incidenceBlock src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) :=
  Incidence.replay_sound (src:=src) (dst:=dst) (count:=count) (n:=n) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes)
    Profile.patterns_sound Restriction.masks_sound hn ok
#print axioms Span.incidence
end T20.PackedCensus
