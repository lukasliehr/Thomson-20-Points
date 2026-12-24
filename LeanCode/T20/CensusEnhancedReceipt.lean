import T20.CensusCachedOps
import T20.CensusCompactFuse
namespace T20.PackedCensus.Cached
open CAP CAP.Enum
noncomputable section

def bundled (dst : Nat → Nat) (count n g w : Nat) :=
  frcN (Thin.totalAt n w) fun total => frcN (Thin.jobsAt n w total) fun jobs =>
  Fused.matchBatch dst g n jobs total && row true true true jobs total count n g w
def replay (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  Thin.windowMap src base size bounds bytes (bundled dst count n)

inductive Covered (src dst : Nat → Nat) (n count : Nat) : Nat → Nat → Prop
 | checked {a size limits w : Nat} : replay src dst count n a size limits w=true → Covered src dst n count a (a+size)
 | join {a b c : Nat} : Covered src dst n count a b → Covered src dst n count b c → Covered src dst n count a c
end
end T20.PackedCensus.Cached
