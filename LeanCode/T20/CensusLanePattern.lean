import T20.CensusLaneLayer
import T20.CensusPatterns
namespace T20.PackedCensus
noncomputable def lanePatternBlock := Batch.replay Profile.patterns Restriction.masks
theorem Span.lanePattern {src dst count n base size bounds bytes} (hn : n<20)
    (ok : lanePatternBlock src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) :=
  Batch.replay_sound (src:=src) (dst:=dst) (count:=count) (n:=n) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes)
    Profile.patterns_sound Restriction.masks_sound hn ok
#print axioms Span.lanePattern
end T20.PackedCensus
