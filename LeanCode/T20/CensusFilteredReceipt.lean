import T20.CensusThinKernel
import T20.CensusHistData
namespace T20.PackedCensus.Thin.Filtered
open CAP CAP.Enum T20.Hull20
noncomputable section

def price (d : Nat) := if Nat.beq d 0 then 0 else 1 <<< (5*(d-4))

def rawValue (h d x y m : Nat) := h+(price (d+1-m)+price (m+3)+price (x+1)+price (y+1))-(price d+price x+price y)

def pricedReject (n h d x y m w : Nat) :=
  (Nat.blt x 20 && Nat.blt y 20 && Nat.blt m 20 && w.testBit ((x*20+y)*20+m)) ||
    !Census.histAllowed (n+1) (rawValue h d x y m)

def applyFour {α : Type} (a b c d : Nat) (f : Nat → Nat → Nat → Nat → α) :=
  frcN a fun x => frcN b fun y => frcN c fun z => frcN d (f x y z)

def missing (n base old i : Nat) (D : RingData) (s r w : Nat) :=
  applyFour (CAP.slot 5 old i) (CAP.slot 5 old (dig D.forward s)) (CAP.slot 5 old (dig D.forward r)) (r-s-1)
    (fun d x y m => pricedReject n base d x y m w)

def cut (width : Nat) (dst : Nat → Nat) (count g n i base old mask jobs total : Nat) (D : RingData) (s r : Nat) :=
  frcN (CAP.slot width D.replies (tri r s)) fun w => frcN (w &&& 1048575) fun k =>
    if Nat.blt k count then
      let arc := arcWord D.prefixes s r i
      matchTag jobs total (w >>> 20) k i arc.1 arc.2
    else missing n base old i D s r mask

def checkedRing (width : Nat) (dst : Nat → Nat) (count n g i base old mask jobs total : Nat) (D : RingData) :=
  ringBasic g n i D && allBelow (fun r => allBelow (fun s => !((Nat.ble (s+2) r && !((s == 0) && (r+1 == D.degree)))) || cut width dst count g n i base old mask jobs total D s r) r) D.degree

def widthAt (n w : Nat) := if Nat.blt (readBytes w (24+2*n+1) 2) 32768 then 128 else 32

def rawSized (width w off : Nat) : RingData :=
  let d := readBytes w off 1
  let plen := (20*(d+1)+7)/8
  RingData.mk d (readBytes w (off+1) 13) (readBytes w (off+14) 13) (readBytes w (off+27) plen)
    (readBytes w (off+27+plen) ((width/8)*(d*(d-1)/2)))

def coreAt (patterns : Words) (jobs total : Nat) (dst : Nat → Nat) (count n g w base old mask witness unused q : Nat) (good : Bool) (width : Nat) :=
  (quickLayout g q && Nat.beq unused 0) && allBelow (fun i =>
    (highSkip n i unused witness old || Thin.tableSkip n i old mask unused good) ||
    frcN (readBytes w (24+2*i) 2) fun off => withRing (rawSized width w off) fun D =>
    frcN (patterns n base (CAP.slot 5 old i)) fun pat => checkedRing width dst count n g i base old pat jobs total D) n

def core (patterns : Words) (jobs total : Nat) (dst : Nat → Nat) (count n g w base old mask witness unused q : Nat) (good : Bool) :=
  frcN (widthAt n w) (coreAt patterns jobs total dst count n g w base old mask witness unused q good)

def withMask (patterns : Words) (jobs total : Nat) (dst : Nat → Nat) (count n g w base old mask : Nat) :=
  Thin.forceB (Thin.allDegrees n old) fun good =>
    Thin.force3 (readBytes w (24+2*n) 1) (col24 g n) (readBytes w 0 24) fun witness unused q =>
      core patterns jobs total dst count n g w base old mask witness unused q good

def withBase (patterns : Words) (jobs total : Nat) (centers : Nat → Nat → Nat) (dst : Nat → Nat) (count n g w base old : Nat) :=
  frcN (centers n base) (withMask patterns jobs total dst count n g w base old)

def row (patterns : Words) (jobs total : Nat) (centers : Nat → Nat → Nat) (dst : Nat → Nat) (count n g w : Nat) :=
  Thin.fromDegrees (degrees g 20) (fun ds => Thin.histLanes ds 20) (withBase patterns jobs total centers dst count n g w)

def bundled (patterns : Words) (centers : Nat → Nat → Nat) (dst : Nat → Nat) (count n g w : Nat) :=
  frcN (totalAt n w) fun total => frcN (jobsAt n w total) fun jobs =>
  jobsOK dst g n jobs total && row patterns jobs total centers dst count n g w

def replay (patterns : Words) (centers : Nat → Nat → Nat) (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  windowMap src base size bounds bytes (bundled patterns centers dst count n)
def block := replay (fun _ _ _ => 0) (fun _ _ => 0)
inductive Covered (src dst : Nat → Nat) (n count : Nat) : Nat → Nat → Prop
  | checked {base len bounds bytes : Nat} : block src dst count n base len bounds bytes=true → Covered src dst n count base (base+len)
  | join {a b c : Nat} : Covered src dst n count a b → Covered src dst n count b c → Covered src dst n count a c
end
end T20.PackedCensus.Thin.Filtered
