import T20.Independent12.MinimumStep
import T20.CensusSparseSound
import T20.CensusPop

noncomputable section
namespace T20.PackedCensus
open CAP Hull20 CensusAssociation

def screened (select : Census.HistSet) (dst : Nat → Nat) (count n g w : Nat) : Bool :=
  if select.contains (fastRows g 20) then Sparse.bundled dst count n g w else true

def minBlock (src dst : Nat → Nat) (count n base size bounds bytes : Nat) (select : Census.HistSet) :=
  windowMap src base size bounds bytes (screened select dst count n)

theorem checked_minimum {src dst : Nat → Nat} {count n base size bounds bytes : Nat}
    {select : Census.HistSet} (hn : n < 20) (ok : minBlock src dst count n base size bounds bytes select = true) :
    MinSpan src dst n count base (base+size) select := by
  intro j lo hi active H split keep
  have r := Relabel.window_at (src:=src) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes)
    (f:=screened select dst count n) ok lo hi
  unfold screened at r
  unfold graphHist at active
  rw [fastRows_eq,if_pos active] at r
  exact Sparse.bundle_ok (dst:=dst) (count:=count) (n:=n) (g:=src j)
    (w:=rowAt bounds bytes (j-base)) hn r split keep

#print axioms checked_minimum
end T20.PackedCensus
