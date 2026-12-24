import T20.CensusProfileRow
import T20.CensusBudgetLayer
namespace T20.PackedCensus
noncomputable def gapBlock := Profile.replay (fun _ _ _ => 0) (Restriction.masks)
theorem Span.gap {src dst count n base size bounds bytes} (hn : n<20)
    (ok : gapBlock src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) :=
  Profile.replay_sound (src:=src) (dst:=dst) (count:=count) (n:=n) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes)
    (fun n h d => Profile.empty_word n h d) Restriction.masks_sound hn ok
#print axioms Span.gap
end T20.PackedCensus
