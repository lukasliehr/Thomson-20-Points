import T20.CensusCenterCoverage
import T20.CensusNetworkLayer
namespace T20.PackedCensus.Center
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section

def collect (g w n old : Nat) (F : Nat → Nat → RingData → Bool) :=
  frcN (readBytes w (24+2*n) 1) fun witness => frcN (col24 g n) fun unused =>
  frcN (readBytes w 0 24) fun q =>
  matrixLayout g q && allBelow (fun i => highSkip n i unused witness old ||
    frcN (readBytes w (24+2*i) 2) fun off => withRing (rawRing w off) fun r => F q i r) n

def solveWith (dst : Nat → Nat) (count n g w base old : Nat) :=
  collect g w n old (fun q i r => Relabel.efficientRing Relabel.switchMatch dst count g q n i base old r)
def fastRow (dst : Nat → Nat) (count n g w : Nat) :=
  force2 (fastRows g 20) (degrees g 20) (solveWith dst count n g w)
def plainRow (dst : Nat → Nat) (count n g w : Nat) :=
  collect g w n (degrees g 20) (fun q i r => Relabel.prunedRing Relabel.switchMatch dst count g q n i r)

theorem solve_eq (dst : Nat → Nat) (count n g w : Nat) :
    solveWith dst count n g w (graphHist g) (degrees g 20) = plainRow dst count n g w :=
  congrArg (collect g w n (degrees g 20)) (funext fun q => funext fun i => funext fun r =>
    Relabel.efficientRing_eq Relabel.switchMatch dst count g q n i r)

theorem row_eq (dst : Nat → Nat) (count n g w : Nat) : fastRow dst count n g w = plainRow dst count n g w :=
  (force2_congr (fastRows g 20) (degrees g 20) (graphHist g) (solveWith dst count n g w) (fastRows_eq g 20)).trans
    (solve_eq dst count n g w)

theorem plain_sound {dst : Nat → Nat} {count n g w : Nat} (hn : n<20)
    (h : plainRow dst count n g w=true) {H} (split : SplitOf (laneGraph 24 g) n H)
    (keep : Census.histAllowed (n+1) (Census.histogram H)=true) :
    ∃ k < count, Same (laneGraph 24 (dst k)) H := by
  apply covered (verify:=Relabel.switchMatch) (q:=readBytes w 0 24) (rings:=fun i => rawRing w (readBytes w (24+2*i) 2))
    (witness:=readBytes w (24+2*n) 1) (Relabel.switch_sound allSwitches) hn _ split keep
  simpa only [plainRow,collect,force_apply,withRing_eq,screenedRow] using h

def block (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  windowMap src base size bounds bytes (fastRow dst count n)
theorem toSpan {src dst : Nat → Nat} {count n base size bounds bytes : Nat} (hn : n<20)
    (ok : block src dst count n base size bounds bytes = true) : Span src dst n count base (base+size) := by
  intro j lo hi H split keep
  let w := rowAt bounds bytes (j-base)
  have h : fastRow dst count n (src j) w=true :=
    Relabel.window_at (src:=src) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes)
      (f:=fastRow dst count n) ok lo hi
  exact plain_sound (dst:=dst) (count:=count) (n:=n) (g:=src j) (w:=w) hn
    ((row_eq dst count n (src j) w).symm.trans h) split keep
#print axioms toSpan
end
end T20.PackedCensus.Center
