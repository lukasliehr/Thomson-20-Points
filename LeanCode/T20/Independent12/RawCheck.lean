import T20.CensusQuick
import T20.Independent12.MinimumStep
import T20.CensusSparseSound
import T20.CensusPop

noncomputable section
namespace T20.PackedCensus
open CAP Hull20 CensusAssociation

def bytePop (m : Nat) :=
  Nat.add (Nat.add (pop8 (Nat.land m 255)) (pop8 (Nat.land (Nat.shiftRight m 8) 255)))
    (pop4 (Nat.land (Nat.shiftRight m 16) 15))

def rawWeight (g j : Nat) :=
  frcN (CAP.slot 24 g j) fun row =>
  frcN (bytePop row) fun d =>
    if Nat.beq d 0 then 0 else Nat.shiftLeft 1 (Nat.mul 5 (Nat.sub d 4))

theorem rawWeight_eq (g j : Nat) :
    rawWeight g j = unitOrZero (pop (CAP.slot 24 g j)) := by
  change (if Nat.beq (fastPop _) 0 then 0 else (1:Nat) <<< (5 * (fastPop _ - 4))) = _
  rw [fastPop_eq, Nat.one_shiftLeft]
  simp only [Nat.beq_eq,unitOrZero,Census.degUnit]

def rawHistogram (g : Nat) :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (rawWeight g 0)) (rawWeight g 1)) (rawWeight g 2)) (rawWeight g 3)) (rawWeight g 4)) (rawWeight g 5)) (rawWeight g 6)) (rawWeight g 7)) (rawWeight g 8)) (rawWeight g 9)) (rawWeight g 10)) (rawWeight g 11)) (rawWeight g 12)) (rawWeight g 13)) (rawWeight g 14)) (rawWeight g 15)) (rawWeight g 16)) (rawWeight g 17)) (rawWeight g 18)) (rawWeight g 19))
theorem rawHistogram_eq (g : Nat) : rawHistogram g = graphHist g := by
  simp only [rawHistogram,rawWeight_eq,graphHist,sumRows]
  rfl

def rawScreen (select : Census.HistSet) (dst : Nat → Nat) (count n g w : Nat) : Bool :=
  frcN (rawHistogram g) fun h =>
    if select.contains h then Sparse.bundled dst count n g w else true
def rawBlock (src dst : Nat → Nat) (count n base size bounds bytes : Nat) (select : Census.HistSet) :=
  windowMap src base size bounds bytes (rawScreen select dst count n)

theorem checked_raw {src dst : Nat → Nat} {count n base size bounds bytes : Nat}
    {select : Census.HistSet} (hn : n < 20) (ok : rawBlock src dst count n base size bounds bytes select = true) :
    MinSpan src dst n count base (base+size) select := by
  intro j lo hi active H split keep
  have r := Relabel.window_at (src:=src) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes)
    (f:=rawScreen select dst count n) ok lo hi
  unfold rawScreen at r
  rw [force_apply,rawHistogram_eq,if_pos active] at r
  exact Sparse.bundle_ok (dst:=dst) (count:=count) (n:=n) (g:=src j)
    (w:=rowAt bounds bytes (j-base)) hn r split keep

#print axioms checked_raw
end T20.PackedCensus
