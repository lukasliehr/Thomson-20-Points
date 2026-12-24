import T20.CensusLanesCore
namespace T20.PackedCensus.Thin
open CAP CAP.Enum
noncomputable section
structure RingData where
  degree : Nat
  forward : Nat
  inverse : Nat
  prefixes : Nat
  replies : Nat
abbrev Words := Nat → Nat → Nat → Nat

def ones (w : Nat) := ((1 <<< (20*w))-1) / ((1 <<< w)-1)

def col24 (g j : Nat) := (g >>> j) &&& (Thin.ones 24)

def rawRow (g i : Nat) := CAP.slot 24 g i &&& 1048575

def belowMask (i : Nat) := (1 <<< i)-1

def layLine (g q i : Nat) := frcN (rawRow g i) fun row =>
  Nat.beq (col24 g i) (PackedCensus.spread row) && !row.testBit i &&
  Nat.beq (row &&& belowMask i) ((q >>> (i*(i-1)/2)) &&& belowMask i)

def quickLayout (g q : Nat) := allBelow (layLine g q) 20

def dig (p i : Nat) := 31 &&& (p >>> (5*i))

def leftCode (fw iv : Nat) := allBelow (fun i => frcN (dig fw i) fun k =>
  Nat.blt k 20 && Nat.beq (dig iv k) i) 20

def prefixSteps (d fw pref : Nat) := Nat.beq (CAP.slot 20 pref 0) 0 &&
  allBelow (fun j => Nat.beq (CAP.slot 20 pref (j+1)) (CAP.slot 20 pref j ||| (1 <<< digit fw j))) d

def ringBasic (g n i : Nat) (D : RingData) :=
  leftCode D.forward D.inverse && Nat.ble 4 D.degree && Nat.blt D.degree n &&
  prefixSteps D.degree D.forward D.prefixes && Nat.beq (rawRow g i) (CAP.slot 20 D.prefixes D.degree) &&
  allBelow (fun j => g.testBit (24 * dig D.forward j + dig D.forward ((j+1)%D.degree))) D.degree

def pop8 (j : Nat) := CAP.slot 4 95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224 j

def pop4 (j : Nat) := CAP.slot 4 4841987667533046032 j

def fastPop (m : Nat) :=
  pop8 (m &&& 255) + pop8 ((m >>> 8) &&& 255) + pop4 ((m >>> 16) &&& 15)

def degrees (g : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => degrees g i + (fastPop (CAP.slot 24 g i)) * 2^(5*i)

def degUnit (d : Nat) := 2^(5*(d-4))

def unitOrZero (d : Nat) := if d = 0 then 0 else degUnit d

def capDegree (n : Nat) := if n=20 then 7 else if n=19 then 10 else if n=18 then 13 else 20

def highSkip (n i raw k old : Nat) := Nat.blt k 20 && (k != i) && (k != n) &&
  Nat.blt (capDegree (n+1)) (CAP.slot 5 old k) && Nat.beq raw 0

def allDegrees (n old : Nat) := allBelow (fun j => frcN (CAP.slot 5 old j) fun d =>
  Nat.beq d 0 || (Nat.ble 4 d && Nat.blt d n)) 20

def tableSkip (n i old mask unused : Nat) (good : Bool) := good && Nat.beq unused 0 && mask.testBit (CAP.slot 5 old i)

def readBytes (w i n : Nat) := (w >>> (8*i)) &&& ((1 <<< (8*n))-1)

def rowAt (bounds bytes j : Nat) :=
  let lo := readBytes bounds (4*j) 4
  let len := readBytes bounds (4*(j+1)) 4 - lo
  readBytes bytes lo len

def withRing {α : Type} (w : RingData) (f : RingData → α) :=
  frcN w.degree fun d => frcN w.forward fun fw => frcN w.inverse fun iv =>
  frcN w.prefixes fun p => frcN w.replies fun r => f ⟨d,fw,iv,p,r⟩

def windowMap (src : Nat → Nat) (base size bounds bytes : Nat) (f : Nat → Nat → Bool) :=
  allBelow (fun j => frcN (rowAt bounds bytes j) fun row =>
    frcN (src (base+j)) fun g => f g row) size

def force3 {α : Type} (x y z : Nat) (f : Nat → Nat → Nat → α) := frcN x fun a => frcN y fun b => frcN z (f a b)

def forceB {α : Type} (b : Bool) (f : Bool → α) := if b then f true else f false

def histLanes (old : Nat) : Nat → Nat
 | 0 => 0
 | j+1 => histLanes old j + unitOrZero (CAP.slot 5 old j)

def fromDegrees {α : Type} (old : Nat) (hist : Nat → Nat) (f : Nat → Nat → α) :=
  frcN old fun ds => frcN (hist ds) fun h => f h ds

def boundary (old : Nat) (D : RingData) (s : Nat) := CAP.slot 5 old (dig D.forward s)

def basis (old : Nat) (D : RingData) : Nat → Nat
 | 0 => 0
 | k+1 => basis old D k ||| (1 <<< (20*boundary old D k+k))

def legalBits (d s : Nat) := PackedCensus.eraseWord (CAP.mask (if Nat.beq s 0 then d-1 else d)) (CAP.mask (s+2))

def absent (d s mask : Nat) := PackedCensus.eraseWord (legalBits d s) (CAP.slot 20 mask s)

def test (old base pos pat : Nat) (D : RingData) (s : Nat) :=
  frcN (absent D.degree s pos) fun m => Nat.beq m 0 ||
  frcN (base &&& (m * CAP.ones 20 20)) fun region =>
    Nat.beq (region &&& ((CAP.slot 400 pat (boundary old D s)) <<< (s+1))) region

def tri (r s : Nat) := r*(r-1)/2+s

def sequence : List (Nat → Nat) → Nat → Nat
 | [], g => g
 | f::fs, g => frcN (f g) (sequence fs)

def layers (p c : Nat) := [
  (fun g => Lanes.stage p g c 1 0), (fun g => Lanes.stage p g c 2 1), (fun g => Lanes.stage p g c 4 2),
  (fun g => Lanes.stage p g c 8 3), (fun g => Lanes.stage p g c 16 4), (fun g => Lanes.stage p g c 8 5),
  (fun g => Lanes.stage p g c 4 6), (fun g => Lanes.stage p g c 2 7), (fun g => Lanes.stage p g c 1 8)]

def run (n g c : Nat) := frcN (Lanes.units n) fun p => sequence (layers p c) g

def field (w off mask : Nat) := Nat.land (Nat.shiftRight w off) mask

def idx (w : Nat) := Nat.land w 1048575

def parentCut (g n w : Nat) := PackedCensus.cutWord g (field w 60 31) n (field w 20 1048575) (field w 40 1048575)

def clip (g : Nat) := CAP.slot 1024 g 0

def gather (base : Nat) (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => gather base f k + (f (base+k) <<< (1024*k))

def job (jobs j : Nat) := CAP.slot 160 jobs j

def source (jobs g n j : Nat) := frcN (job jobs j) fun w => clip (parentCut g n w)

def target (jobs : Nat) (dst : Nat → Nat) (j : Nat) := clip (dst (idx (job jobs j)))

def code (jobs j : Nat) := Nat.shiftRight (job jobs j) 65

def groupCheck (dst : Nat → Nat) (g n jobs base len : Nat) :=
  frcN (gather base (source jobs g n) len) fun a =>
  frcN (gather base (target jobs dst) len) fun b =>
  frcN (gather base (code jobs) len) fun c => Nat.beq (run len a c) b

def allGroups (f : Nat → Nat → Bool) (total : Nat) := allBelow (fun batch =>
  frcN (batch*16) fun start => f start (min 16 (total-start))) ((total+15)/16)

def jobsOK (dst : Nat → Nat) (g n jobs total : Nat) := allGroups (groupCheck dst g n jobs) total

def matchTag (jobs total j k i m a : Nat) := Nat.blt j total &&
  frcN (job jobs j) fun w => Nat.beq (idx w) k && Nat.beq (field w 60 31) i &&
    Nat.beq (field w 20 1048575) m && Nat.beq (field w 40 1048575) a

def posWord (D : RingData) := D.replies >>> (32*(D.degree*(D.degree-1)/2))

def matchOne (count i jobs total : Nat) (D : RingData) (s r : Nat) :=
  frcN (CAP.slot 32 D.replies (tri r s)) fun w => frcN (w &&& 1048575) fun k =>
    Nat.blt k count && (let arc := arcWord D.prefixes s r i
                        matchTag jobs total (w >>> 20) k i arc.1 arc.2)

def checkedRing (count n g i old pat jobs total : Nat) (D : RingData) :=
  ringBasic g n i D && frcN (basis old D D.degree) fun B => frcN (posWord D) fun pos =>
    allBelow (fun s => test old B pos pat D s &&
      frcN (CAP.slot 20 pos s) fun row => Nat.beq row 0 ||
        allBelow (fun r => !(row.testBit r) || matchOne count i jobs total D s r) D.degree) D.degree

def readMarkedRing (w off : Nat) : RingData :=
  let d := readBytes w off 1
  let plen := (20*(d+1)+7)/8
  RingData.mk d (readBytes w (off+1) 13) (readBytes w (off+14) 13) (readBytes w (off+27) plen)
    (readBytes w (off+27+plen) (4*(d*(d-1)/2)+(20*d+7)/8))

def coreAt (patterns : Words) (jobs total : Nat) (dst : Nat → Nat) (count n g w base old mask witness unused q : Nat) (good : Bool) (width : Nat) :=
  (quickLayout g q && Nat.beq unused 0) && allBelow (fun i =>
    (highSkip n i unused witness old || tableSkip n i old mask unused good) ||
    frcN (readBytes w (24+2*i) 2) fun off => withRing (readMarkedRing w off) fun D =>
    frcN (patterns n base (CAP.slot 5 old i)) fun pat => checkedRing count n g i old pat jobs total D) n

def core (patterns : Words) (jobs total : Nat) (dst : Nat → Nat) (count n g w base old mask witness unused q : Nat) (good : Bool) :=
  frcN 32 (coreAt patterns jobs total dst count n g w base old mask witness unused q good)

def withMask (patterns : Words) (jobs total : Nat) (dst : Nat → Nat) (count n g w base old mask : Nat) :=
  forceB (allDegrees n old) fun good =>
    force3 (readBytes w (24+2*n) 1) (col24 g n) (readBytes w 0 24) fun witness unused q =>
      core patterns jobs total dst count n g w base old mask witness unused q good

def withBase (patterns : Words) (jobs total : Nat) (centers : Nat → Nat → Nat) (dst : Nat → Nat) (count n g w base old : Nat) :=
  frcN (centers n base) (withMask patterns jobs total dst count n g w base old)

def row (patterns : Words) (jobs total : Nat) (centers : Nat → Nat → Nat) (dst : Nat → Nat) (count n g w : Nat) :=
  fromDegrees (degrees g 20) (fun ds => histLanes ds 20) (withBase patterns jobs total centers dst count n g w)

def totalAt (n w : Nat) := Nat.land (readBytes w (24+2*n+1) 2) 32767

def jobsAt (n w total : Nat) := readBytes w (readBytes w (24+2*n+3) 2) (20*total)

def bundled (patterns : Words) (centers : Nat → Nat → Nat) (dst : Nat → Nat) (count n g w : Nat) :=
  frcN (totalAt n w) fun total => frcN (jobsAt n w total) fun jobs =>
  jobsOK dst g n jobs total && row patterns jobs total centers dst count n g w

def replay (patterns : Words) (centers : Nat → Nat → Nat) (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  windowMap src base size bounds bytes (bundled patterns centers dst count n)

end
end T20.PackedCensus.Thin
