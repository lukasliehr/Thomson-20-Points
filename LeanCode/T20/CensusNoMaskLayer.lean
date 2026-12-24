import T20.CensusProfileRow
namespace T20.PackedCensus
noncomputable def noMaskBlock := Profile.replay (fun _ _ _ => 0) (fun _ _ => 0)
theorem Span.noMask {src dst count n base size bounds bytes} (hn : n<20)
    (ok : noMaskBlock src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) :=
  Profile.replay_sound (src:=src) (dst:=dst) (count:=count) (n:=n) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes)
    (fun n h d => Profile.empty_word n h d) (fun _ _ _ _ e => by simp at e) hn ok
#print axioms Span.noMask
end T20.PackedCensus
