import T20.CensusRelabelFast
import T20.CensusSwitches
namespace T20.PackedCensus
noncomputable section
def allSwitches : Net.Stages := ⟨Net.all1,Net.all2,Net.all4,Net.all8,Net.all16⟩
def switchedBlock := Relabel.block Relabel.switchMatch
theorem Span.switched {src dst count n base size bounds bytes} (hn : n<20)
    (ok : switchedBlock src dst count n base size bounds bytes = true) : Span src dst n count base (base+size) :=
  Relabel.toSpan (src:=src) (dst:=dst) (count:=count) (n:=n) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes) (Relabel.switch_sound allSwitches) hn ok
#print axioms Span.switched
end
end T20.PackedCensus
