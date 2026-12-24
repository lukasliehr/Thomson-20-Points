import T20.CensusPrunedLevel
namespace T20.PackedCensus
open CAP CAP.Enum T20.Hull20
noncomputable section
def readBytes (w i n : Nat) := (w >>> (8*i)) &&& ((1 <<< (8*n))-1)
def rawRing (w off : Nat) : RingData :=
  let d := readBytes w off 1
  let plen := (20*(d+1)+7)/8
  ⟨d,readBytes w (off+1) 13,readBytes w (off+14) 13,
    readBytes w (off+27) plen,readBytes w (off+27+plen) (16*(d*(d-1)/2))⟩
def streamRow (dst : Nat → Nat) (count n g w : Nat) :=
  prunedRow dst count g (readBytes w 0 24) n (fun i => rawRing w (readBytes w (24+2*i) 2))

theorem streamRow_sound {dst : Nat → Nat} {count n g w : Nat} (hn : n<20)
    (ok : streamRow dst count n g w = true) {H} (split : SplitOf (T20.CensusAssociation.laneGraph 24 g) n H)
    (keep : Census.histAllowed (n+1) (Census.histogram H) = true) :
    ∃ k < count, Same (T20.CensusAssociation.laneGraph 24 (dst k)) H :=
  coveredPruned (dst:=dst) (count:=count) (n:=n) (g:=g) (q:=readBytes w 0 24)
    (rings:=fun i => rawRing w (readBytes w (24+2*i) 2)) hn ok split keep

def rowAt (bounds bytes j : Nat) :=
  let lo := readBytes bounds (4*j) 4
  let len := readBytes bounds (4*(j+1)) 4 - lo
  readBytes bytes lo len

def streamBlock (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  allBelow (fun j => frcN (rowAt bounds bytes j) fun row =>
    frcN (src (base+j)) fun g => streamRow dst count n g row) size

theorem streamBlock_sound {src dst : Nat → Nat} {count n base size bounds bytes : Nat}
    (hn : n < 20) (ok : streamBlock src dst count n base size bounds bytes = true)
    {j : Nat} (lo : base ≤ j) (hi : j < base+size) {H}
    (split : SplitOf (T20.CensusAssociation.laneGraph 24 (src j)) n H)
    (keep : Census.histAllowed (n+1) (Census.histogram H) = true) :
    ∃ k < count, Same (T20.CensusAssociation.laneGraph 24 (dst k)) H := by
  unfold streamBlock at ok
  have h := (allBelow_iff _ _).mp ok (j-base) (by omega)
  change streamRow dst count n (src (base+(j-base))) (rowAt bounds bytes (j-base)) = true at h
  rw [show base+(j-base)=j by omega] at h
  exact streamRow_sound (dst:=dst) (count:=count) (n:=n) (g:=src j) (w:=_) hn h split keep
end
end T20.PackedCensus
