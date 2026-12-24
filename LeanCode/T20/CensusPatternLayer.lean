import T20.CensusProfileRow
import T20.CensusPatterns
import T20.CensusBudgetLayer
namespace T20.PackedCensus
noncomputable def patternBlock := Profile.replay (Profile.patterns) (Restriction.masks)
theorem Span.pattern {src dst count n base size bounds bytes} (hn : n<20)
    (ok : patternBlock src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) :=
  Profile.replay_sound (src:=src) (dst:=dst) (count:=count) (n:=n) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes)
    Profile.patterns_sound Restriction.masks_sound hn ok
#print axioms Span.pattern
end T20.PackedCensus
