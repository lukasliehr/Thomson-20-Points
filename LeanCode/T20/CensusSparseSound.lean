import T20.CensusSparseRing
import T20.CensusOptimizedSpan
import T20.CensusCachedWords
namespace T20.PackedCensus.Sparse
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section
set_option maxHeartbeats 50000

theorem core_ok {dst : Nat → Nat} {jobs total count n g w mask witness q : Nat} {pat : Nat → Nat}
    (cert : ∀ d, Profile.SafeWord n (graphHist g) d (pat d)) (valid : Restriction.NoCases n (graphHist g) mask)
    (bundle : ∀ j<total, Batch.Matched dst g n jobs j) (hn : n<20)
    (ok : core pat jobs total count n g w (degrees g 20) mask witness (col24 g n) q (Restriction.allDegrees n (degrees g 20))=true)
    {H : AdjTable} (split : SplitOf (laneGraph 24 g) n H) (keep : Census.histAllowed (n+1) (Census.histogram H)=true) :
    ∃ j<count, Same (laneGraph 24 (dst j)) H := by
  unfold core at ok
  rw [Thin.layout_eq] at ok
  obtain ⟨head,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lay,unused⟩ := Bool.and_eq_true_iff.mp head
  have eq := layout_spec lay
  rw [eq] at split
  obtain ⟨i,u,v,B,hi,act,rel⟩ := split
  obtain skipped|yes := Bool.or_eq_true_iff.mp ((allBelow_iff _ _).mp rows i.val hi)
  · rw [Thin.high_eq,Thin.table_eq] at skipped
    obtain high|empty := Bool.or_eq_true_iff.mp skipped
    · exact False.elim (cannot_split hn high (by rw [eq];exact rel true) keep)
    · exact False.elim (Restriction.table_no_cut hn hi eq valid empty (by rw [eq];exact act) (by rw [eq];exact rel true) keep)
  · simp only [force_apply,Thin.withRing_apply] at yes
    exact geometry (dst:=dst) (g:=g) (n:=n) (i:=i) hn hi eq (Nat.eq_of_beq_eq_true unused) cert bundle yes act rel keep

theorem binding (pat : Nat → Nat) (jobs total count n g w h old : Nat) :
    coreInput pat jobs total count n g w h old =
      core pat jobs total count n g w old (Restriction.masks n h) (readBytes w (24+2*n) 1) (col24 g n)
        (readBytes w 0 24) (Restriction.allDegrees n old) := by
  have fb : @Thin.forceB=@Budget.forceB := rfl
  have ft : @Thin.force3=@Compact.force3 := rfl
  have deg : Thin.allDegrees=Restriction.allDegrees := rfl
  have col : Thin.col24=CensusAssociation.col24 := rfl
  simp only [coreInput,force_apply,fb,ft,deg,col,Thin.centersAgree,Thin.read_eq,Budget.forceB_eq,Compact.force3_eq]

theorem input_ok {jobs total count n g w h old : Nat} (ok : input jobs total count n g w h old=true) :
    coreInput (ProfileCache.extract (ProfileCache.bank n h)) jobs total count n g w h old=true := by
  unfold input at ok
  rw [force_apply] at ok
  exact ok

theorem row_ok {dst : Nat → Nat} {jobs total count n g w : Nat}
    (bundle : ∀ j<total, Batch.Matched dst g n jobs j) (hn : n<20)
    (ok : row jobs total count n g w=true) {H : AdjTable} (split : SplitOf (laneGraph 24 g) n H)
    (keep : Census.histAllowed (n+1) (Census.histogram H)=true) : ∃ j<count, Same (laneGraph 24 (dst j)) H := by
  have a := Cached.state_ok (fn:=input jobs total count n g w) (g:=g) ok
  have b := input_ok (jobs:=jobs) (total:=total) (count:=count) (n:=n) (g:=g) (w:=w) (h:=graphHist g) (old:=degrees g 20) a
  have v := (binding (ProfileCache.extract (ProfileCache.bank n (graphHist g))) jobs total count n g w (graphHist g) (degrees g 20)).symm.trans b
  exact core_ok (dst:=dst) (jobs:=jobs) (total:=total) (count:=count) (n:=n) (g:=g) (w:=w) (ProfileCache.safe _ _)
    (Restriction.masks_sound n (graphHist g)) bundle hn v split keep

theorem bundle_ok {dst : Nat → Nat} {count n g w : Nat} (hn : n<20) (ok : bundled dst count n g w=true)
    {H} (split : SplitOf (laneGraph 24 g) n H) (keep : Census.histAllowed (n+1) (Census.histogram H)=true) :
    ∃ j<count, Same (laneGraph 24 (dst j)) H := by
  let size := Thin.totalAt n w
  let js := Thin.jobsAt n w size
  have h := Batch.unpack (a:=size) (f:=Thin.jobsAt n w)
    (P:=fun len z => Fused.matchBatch dst g n z len && row z len count n g w) ok
  obtain ⟨mat,r⟩ := Bool.and_eq_true_iff.mp h
  exact row_ok (dst:=dst) (jobs:=js) (total:=size) (count:=count) (n:=n) (g:=g) (w:=w)
    (Fused.matches_sound (dst:=dst) (g:=g) (n:=n) (jobs:=js) (total:=size) mat) hn r split keep
theorem toSpan {src dst : Nat → Nat} {count n base size bounds bytes : Nat} (hn : n<20)
    (ok : replay src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) := by
  intro j lo hi H split keep
  have eq : Thin.windowMap=PackedCensus.windowMap := rfl
  unfold replay at ok
  rw [eq] at ok
  exact bundle_ok (dst:=dst) (count:=count) (n:=n) (g:=src j) (w:=rowAt bounds bytes (j-base)) hn
    (Relabel.window_at (src:=src) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes) (f:=bundled dst count n) ok lo hi) split keep
theorem Covered.sound {src dst n count a b} (hn : n<20) (h : Covered src dst n count a b) : Span src dst n count a b := by
  induction h with
  | checked ok => exact toSpan hn ok
  | join _ _ left right => exact Span.join left right
#print axioms Covered.sound
end
end T20.PackedCensus.Sparse
