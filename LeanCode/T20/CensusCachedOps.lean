import T20.CensusThinTables
import T20.CensusCacheData
import T20.CensusTagCore
namespace T20.PackedCensus.Cached
open CAP CAP.Enum
noncomputable section
def partialBasic (g n i old : Nat) (D : Thin.RingData) :=
  Nat.ble 4 D.degree && Nat.blt D.degree n && Nat.beq (CAP.slot 5 old i) D.degree &&
  Thin.prefixSteps D.degree D.forward D.prefixes &&
  Nat.beq (Thin.rawRow g i) (CAP.slot 20 D.prefixes D.degree) &&
  allBelow (fun j => g.testBit (24*Thin.dig D.forward j+Thin.dig D.forward ((j+1)%D.degree))) D.degree

def matchOne (compact : Bool) (count i jobs total : Nat) (D : Thin.RingData) (s r : Nat) :=
  frcN (CAP.slot 32 D.replies (Thin.tri r s)) fun w => frcN (w &&& 1048575) fun k =>
    Nat.blt k count &&
      (let arc := arcWord D.prefixes s r i
       if compact then Fused.compactTag jobs total (w >>> 20) k i arc.1 arc.2
       else Thin.matchTag jobs total (w >>> 20) k i arc.1 arc.2)

def ring (short compact : Bool) (count n g i old pat jobs total : Nat) (D : Thin.RingData) :=
  (if short then partialBasic g n i old D else Thin.ringBasic g n i D) &&
    frcN (Thin.basis old D D.degree) fun b => frcN (Thin.posWord D) fun pos =>
      allBelow (fun s => Thin.test old b pos pat D s &&
        frcN (CAP.slot 20 pos s) fun row => Nat.beq row 0 ||
        allBelow (fun r => !(row.testBit r) || matchOne compact count i jobs total D s r) D.degree) D.degree

def core (short compact : Bool) (pat : Nat → Nat) (jobs total count n g w old mask witness unused q : Nat) (good : Bool) :=
  (Thin.quickLayout g q && Nat.beq unused 0) && allBelow (fun i =>
    (Thin.highSkip n i unused witness old || Thin.tableSkip n i old mask unused good) ||
    frcN (Thin.readBytes w (24+2*i) 2) fun off => Thin.withRing (Thin.readMarkedRing w off) fun D =>
    frcN (pat (CAP.slot 5 old i)) fun v => ring short compact count n g i old v jobs total D) n

def coreInput (short compact : Bool) (pat : Nat → Nat) (jobs total count n g w h old : Nat) :=
  frcN (Thin.centers n h) fun mask => Thin.forceB (Thin.allDegrees n old) fun good =>
  Thin.force3 (Thin.readBytes w (24+2*n) 1) (Thin.col24 g n) (Thin.readBytes w 0 24) fun witness unused q =>
    core short compact pat jobs total count n g w old mask witness unused q good

def cachedInput (short compact : Bool) (jobs total count n g w h old : Nat) :=
  frcN (ProfileCache.bank n h) fun v => coreInput short compact (ProfileCache.extract v) jobs total count n g w h old
def directInput (short compact : Bool) (jobs total count n g w h old : Nat) :=
  coreInput short compact (Thin.patterns n h) jobs total count n g w h old
def row (short compact cached : Bool) (jobs total count n g w : Nat) :=
  Thin.fromDegrees (Thin.degrees g 20) (fun ds => Thin.histLanes ds 20)
    (if cached then cachedInput short compact jobs total count n g w else directInput short compact jobs total count n g w)

def rowOnly (short compact cached : Bool) (count n g w : Nat) :=
  frcN (Thin.totalAt n w) fun total => frcN (Thin.jobsAt n w total) fun jobs =>
    row short compact cached jobs total count n g w

end
end T20.PackedCensus.Cached
