import T20.CensusLanePadding
import T20.CensusLanePattern
namespace T20.PackedCensus.Batch
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
open T20.PackedCensus.Profile (SafeWord)
noncomputable section
def padded (patterns : Words) (centers : Nat → Nat → Nat) (dst : Nat → Nat) (count n g w : Nat) :=
  frcN (totalAt n w) fun total => frcN (jobsAt n w total) fun jobs =>
  saltedJobs dst g n jobs total && row patterns jobs total centers dst count n g w
theorem padded_sound {patterns : Words} (cert : ∀ n h d, SafeWord n h d (patterns n h d))
    {centers : Nat → Nat → Nat} (valid : ∀ n h, Restriction.NoCases n h (centers n h))
    {dst : Nat → Nat} {count n g w : Nat} (hn : n<20) (ok : padded patterns centers dst count n g w=true)
    {H} (split : SplitOf (laneGraph 24 g) n H) (keep : Census.histAllowed (n+1) (Census.histogram H)=true) :
    ∃ j<count, Same (laneGraph 24 (dst j)) H := by
  let size := totalAt n w
  let js := jobsAt n w size
  have h := unpack (a:=size) (f:=jobsAt n w)
    (P:=fun len z => saltedJobs dst g n z len && row patterns z len centers dst count n g w) ok
  obtain ⟨batch,work⟩ := Bool.and_eq_true_iff.mp h
  exact row_sound (patterns:=patterns) (centers:=centers) (dst:=dst) (count:=count) (n:=n) (g:=g) (w:=w)
    (jobs:=js) (total:=size) cert valid (fun j hj => salted_all (dst:=dst) (g:=g) (n:=n) (jobs:=js) (total:=size) batch hj) hn work split keep

def paddingReplay (patterns : Words) (centers : Nat → Nat → Nat) (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  windowMap src base size bounds bytes (padded patterns centers dst count n)
theorem paddingReplay_sound {patterns : Words} (cert : ∀ n h d, SafeWord n h d (patterns n h d))
    {centers : Nat → Nat → Nat} (valid : ∀ n h, Restriction.NoCases n h (centers n h))
    {src dst : Nat → Nat} {count n base size bounds bytes : Nat} (hn : n<20)
    (ok : paddingReplay patterns centers src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) := by
  intro j lo hi H split keep
  exact padded_sound cert valid (dst:=dst) (count:=count) (n:=n) (g:=src j) (w:=rowAt bounds bytes (j-base)) hn
    (Relabel.window_at (src:=src) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes) (f:=padded patterns centers dst count n) ok lo hi) split keep
end
end T20.PackedCensus.Batch
namespace T20.PackedCensus
noncomputable def taggedBlock := Batch.paddingReplay Profile.patterns Restriction.masks
theorem Span.tagged {src dst count n base size bounds bytes} (hn : n<20)
    (ok : taggedBlock src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) :=
  Batch.paddingReplay_sound (src:=src) (dst:=dst) (count:=count) (n:=n) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes)
    Profile.patterns_sound Restriction.masks_sound hn ok
#print axioms Span.tagged
end T20.PackedCensus
