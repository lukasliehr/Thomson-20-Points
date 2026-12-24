import T20.CensusBudgetCoverage
namespace T20.PackedCensus.Budget
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section

def evaluate (dst : Nat → Nat) (count n g w base old mask witness unused q : Nat) (good : Bool) :=
  quickLayout g q && allBelow (fun i =>
    (highSkip n i unused witness old || Restriction.tableSkip n i old mask unused good) ||
    frcN (readBytes w (24+2*i) 2) fun off => withRing (rawRing w off) (Compact.ringCheck dst count n g i base old)) n
def forceB {α : Type} (b : Bool) (f : Bool → α) := if b then f true else f false
theorem forceB_eq {α : Type} (b : Bool) (f : Bool → α) : forceB b f = f b := by cases b <;> rfl

def withMask (dst : Nat → Nat) (count n g w base old mask : Nat) :=
  forceB (Restriction.allDegrees n old) fun good =>
    Compact.force3 (readBytes w (24+2*n) 1) (col24 g n) (readBytes w 0 24) fun witness unused q =>
      evaluate dst count n g w base old mask witness unused q good
def withBase (lookup : Nat → Nat → Nat) (dst : Nat → Nat) (count n g w base old : Nat) :=
  frcN (lookup n base) (withMask dst count n g w base old)
def histLanes (old : Nat) : Nat → Nat
 | 0 => 0
 | j+1 => histLanes old j + unitOrZero (CAP.slot 5 old j)
theorem histLanes_sum (old n : Nat) : histLanes old n = ∑ j ∈ Finset.range n, unitOrZero (CAP.slot 5 old j) := by
  induction n with
  | zero => simp [histLanes]
  | succ n ih => rw [histLanes,ih,Finset.sum_range_succ]
theorem degree_hist (g : Nat) : histLanes (degrees g 20) 20 = graphHist g := by
  rw [histLanes_sum,←Fin.sum_univ_eq_sum_range,hist_sum]
  simp only [degreeAt]
def fromDegrees {α : Type} (old : Nat) (hist : Nat → Nat) (f : Nat → Nat → α) :=
  frcN old fun ds => frcN (hist ds) fun h => f h ds
theorem fromDegrees_eq {α : Type} (old v : Nat) (hist : Nat → Nat) (f : Nat → Nat → α) (e : hist old=v) :
    fromDegrees old hist f = f v old := by rw [fromDegrees,force_apply,force_apply,e]
def row (lookup : Nat → Nat → Nat) (dst : Nat → Nat) (count n g w : Nat) :=
  fromDegrees (degrees g 20) (fun ds => histLanes ds 20) (withBase lookup dst count n g w)

theorem evaluated {dst : Nat → Nat} {count n g w q witness mask : Nat} (hn : n<20)
    (ok : evaluate dst count n g w (graphHist g) (degrees g 20) mask witness (col24 g n) q (Restriction.allDegrees n (degrees g 20))=true) :
    screenedRow Relabel.switchMatch dst count g q n witness mask (fun i => rawRing w (readBytes w (24+2*i) 2)) = true := by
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
    apply vi ▸ Compact.ring_sound (i:=vertex i) (q:=q) hn eq _
    rw [vi]
    exact t

theorem runWith_eq (dst : Nat → Nat) (count n g w base old mask : Nat) :
    withMask dst count n g w base old mask =
    evaluate dst count n g w base old mask (readBytes w (24+2*n) 1) (col24 g n) (readBytes w 0 24) (Restriction.allDegrees n old) := by
  unfold withMask
  rw [forceB_eq,Compact.force3_eq]

theorem row_sound {lookup : Nat → Nat → Nat} (valid : ∀ n h, Restriction.NoCases n h (lookup n h))
    {dst : Nat → Nat} {count n g w : Nat} (hn : n<20) (ok : row lookup dst count n g w=true)
    {H} (split : SplitOf (laneGraph 24 g) n H) (keep : Census.histAllowed (n+1) (Census.histogram H)=true) :
    ∃ k<count, Same (laneGraph 24 (dst k)) H := by
  let h := graphHist g
  let ds := degrees g 20
  let m := lookup n h
  have e1 := (fromDegrees_eq ds h (fun w => histLanes w 20) (withBase lookup dst count n g w) (degree_hist g)).symm.trans ok
  have e2 := (force_apply m (withMask dst count n g w h ds)).symm.trans e1
  have e3 := (runWith_eq dst count n g w h ds m).symm.trans e2
  exact covered (witness:=readBytes w (24+2*n) 1) (q:=readBytes w 0 24) (rings:=fun i => rawRing w (readBytes w (24+2*i) 2))
    (Relabel.switch_sound allSwitches) (valid n h) hn (evaluated hn e3) split keep

def replay (lookup : Nat → Nat → Nat) (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  windowMap src base size bounds bytes (row lookup dst count n)
theorem replay_sound {lookup : Nat → Nat → Nat} (valid : ∀ n h, Restriction.NoCases n h (lookup n h))
    {src dst : Nat → Nat} {count n base size bounds bytes : Nat} (hn : n<20)
    (ok : replay lookup src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) := by
  intro j lo hi H split keep
  exact row_sound valid (dst:=dst) (count:=count) (n:=n) (g:=src j) (w:=rowAt bounds bytes (j-base)) hn
    (Relabel.window_at (src:=src) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes) (f:=row lookup dst count n) ok lo hi) split keep
end
end T20.PackedCensus.Budget
