import T20.CensusLocalReject
namespace T20.PackedCensus
open T20.Hull20 CAP CAP.Enum
noncomputable section
set_option maxHeartbeats 60000

def force2 {α : Type} (a b : Nat) (f : Nat → Nat → α) := frcN a fun x => frcN b (f x)
theorem force2_congr {α : Type} (a b x : Nat) (f : Nat → Nat → α) (h : a=x) :
    force2 a b f = f x b := by rw [force2,force_apply,force_apply,h]

def collectRow (g w n : Nat) (F : Nat → Nat → RingData → Bool) :=
  frcN (readBytes w 0 24) fun q =>
    matrixLayout g q && allBelow (fun i => frcN (readBytes w (24+2*i) 2) fun off =>
      withRing (rawRing w off) fun r => F q i r) n

def selectWith (dst : Nat → Nat) (count n g w base old : Nat) :=
  collectRow g w n (fun q i r => selectiveRing dst count g q n i base old r)

def selectiveRow (dst : Nat → Nat) (count n g w : Nat) :=
  force2 (fastRows g 20) (degrees g 20) (selectWith dst count n g w)

theorem chosenRow_eq (dst : Nat → Nat) (count n g w : Nat) :
    selectWith dst count n g w (graphHist g) (degrees g 20) = lateRow dst count n g w :=
  congrArg (collectRow g w n) (funext fun q => funext fun i => funext fun r =>
    selectiveRing_eq dst count g q n i r)

theorem selectiveRow_eq (dst : Nat → Nat) (count n g w : Nat) :
    selectiveRow dst count n g w = lateRow dst count n g w :=
  (force2_congr (fastRows g 20) (degrees g 20) (graphHist g) (selectWith dst count n g w) (fastRows_eq g 20)).trans
    (chosenRow_eq dst count n g w)

def windowMap (src : Nat → Nat) (base size bounds bytes : Nat) (f : Nat → Nat → Bool) :=
  allBelow (fun j => frcN (rowAt bounds bytes j) fun row =>
    frcN (src (base+j)) fun g => f g row) size

def selectiveBlock (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  windowMap src base size bounds bytes (selectiveRow dst count n)

theorem selectiveBlock_eq (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :
    selectiveBlock src dst count n base size bounds bytes = lateBlock src dst count n base size bounds bytes :=
  congrArg (windowMap src base size bounds bytes)
    (funext fun g => funext fun w => selectiveRow_eq dst count n g w)

theorem Span.selective {src dst count n base size bounds bytes} (hn : n < 20)
    (ok : selectiveBlock src dst count n base size bounds bytes = true) : Span src dst n count base (base+size) :=
  Span.late (src:=src) (dst:=dst) (count:=count) (n:=n) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes) hn
    ((selectiveBlock_eq src dst count n base size bounds bytes).symm.trans ok)
end
end T20.PackedCensus
