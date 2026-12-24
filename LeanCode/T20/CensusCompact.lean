import T20.CensusRingBasic
import T20.CensusCenterLayer
namespace T20.PackedCensus.Compact
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section
def ringCheck (dst : Nat → Nat) (count n g i base old : Nat) (D : RingData) :=
  ringBasic g n i D && allBelow (fun r => allBelow (fun s => !(Census.legal D.ring s r) ||
    Relabel.efficientCut Relabel.switchMatch dst count g n i base old D s r) r) D.degree

theorem ring_sound {dst : Nat → Nat} {count n g q : Nat} {i : Vertex} {D : RingData}
    (hn : n<20) (eq : laneGraph 24 g = Census.edge q)
    (ok : ringCheck dst count n g i.val (graphHist g) (degrees g 20) D=true) :
    Relabel.prunedRing Relabel.switchMatch dst count g q n i.val D=true := by
  obtain ⟨bc,all⟩ := Bool.and_eq_true_iff.mp ok
  have real := basic_ring hn eq bc
  have vi : vertex i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,?_⟩
  · rw [vi,Bool.and_eq_true]
    exact real
  · simpa only [Relabel.prunedCuts,Relabel.efficientCut_eq] using all

def inspect (dst : Nat → Nat) (count n g w base old witness unused q : Nat) :=
  quickLayout g q && allBelow (fun i => highSkip n i unused witness old ||
    frcN (readBytes w (24+2*i) 2) fun off => withRing (rawRing w off) (ringCheck dst count n g i base old)) n
def force3 {α : Type} (x y z : Nat) (f : Nat → Nat → Nat → α) := frcN x fun a => frcN y fun b => frcN z (f a b)
theorem force3_eq {α : Type} (x y z : Nat) (f : Nat → Nat → Nat → α) : force3 x y z f = f x y z := rfl
def withBase (dst : Nat → Nat) (count n g w base old : Nat) :=
  force3 (readBytes w (24+2*n) 1) (col24 g n) (readBytes w 0 24) (inspect dst count n g w base old)

def row (dst : Nat → Nat) (count n g w : Nat) :=
  force2 (fastRows g 20) (degrees g 20) (withBase dst count n g w)

theorem inspect_ok {dst : Nat → Nat} {count n g w q witness : Nat} (hn : n<20)
    (ok : inspect dst count n g w (graphHist g) (degrees g 20) witness (col24 g n) q=true) :
    Center.screenedRow Relabel.switchMatch dst count g q n witness (fun i => rawRing w (readBytes w (24+2*i) 2)) = true := by
  obtain ⟨layout,rows⟩ := Bool.and_eq_true_iff.mp ok
  have eq := layout_spec layout
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,(allBelow_iff _ _).mpr (fun i hi => ?_)⟩
  · unfold matrixLayout Census.allPairs Census.allV
    apply (allBelow_iff _ _).mpr
    intro a ha
    apply (allBelow_iff _ _).mpr
    intro b hb
    exact beq_iff_eq.mpr (congrFun (congrFun eq _) _)
  · have z := (allBelow_iff _ _).mp rows i hi
    rw [Bool.or_eq_true] at z ⊢
    refine z.imp_right (fun t => ?_)
    simp only [force_apply,withRing_eq] at t
    have vi : (vertex i).val=i := Nat.mod_eq_of_lt (hi.trans hn)
    apply vi ▸ ring_sound (i:=vertex i) (q:=q) hn eq _
    rw [vi]
    exact t

theorem row_sound {dst : Nat → Nat} {count n g w : Nat} (hn : n<20) (ok : row dst count n g w=true)
    {H} (split : SplitOf (laneGraph 24 g) n H) (keep : Census.histAllowed (n+1) (Census.histogram H)=true) :
    ∃ k < count, Same (laneGraph 24 (dst k)) H := by
  have a := (force2_congr (fastRows g 20) (degrees g 20) (graphHist g) (withBase dst count n g w) (fastRows_eq g 20)).symm.trans ok
  have b := (force3_eq (readBytes w (24+2*n) 1) (col24 g n) (readBytes w 0 24)
    (inspect dst count n g w (graphHist g) (degrees g 20))).symm.trans a
  exact Center.covered (witness:=readBytes w (24+2*n) 1) (q:=readBytes w 0 24)
    (rings:=fun i => rawRing w (readBytes w (24+2*i) 2)) (Relabel.switch_sound allSwitches) hn
    (inspect_ok hn b) split keep

def block (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  windowMap src base size bounds bytes (row dst count n)
theorem toSpan {src dst : Nat → Nat} {count n base size bounds bytes : Nat} (hn : n<20)
    (ok : block src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) := by
  intro j lo hi H split keep
  exact row_sound (dst:=dst) (count:=count) (n:=n) (g:=src j) (w:=rowAt bounds bytes (j-base)) hn
    (Relabel.window_at (src:=src) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes) (f:=row dst count n) ok lo hi) split keep
#print axioms toSpan
end
end T20.PackedCensus.Compact
