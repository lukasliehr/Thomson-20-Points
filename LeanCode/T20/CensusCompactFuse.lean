import T20.CensusFusedCore
import T20.CensusLanes512Core
namespace T20.PackedCensus.Fused
open CAP CAP.Enum
noncomputable section
def stages512 (p c : Nat) := [
  (fun g => Lanes512.stage p g c 1 0), (fun g => Lanes512.stage p g c 2 1), (fun g => Lanes512.stage p g c 4 2),
  (fun g => Lanes512.stage p g c 8 3), (fun g => Lanes512.stage p g c 16 4), (fun g => Lanes512.stage p g c 8 5),
  (fun g => Lanes512.stage p g c 4 6), (fun g => Lanes512.stage p g c 2 7), (fun g => Lanes512.stage p g c 1 8)]
def routed512 (n g c : Nat) := frcN (Lanes512.units n) fun p => Thin.sequence (stages512 p c) g
def matchBatch (dst : Nat → Nat) (g n jobs total : Nat) := allSlices 64 (group routed512 512 dst g n jobs) total
end
end T20.PackedCensus.Fused
