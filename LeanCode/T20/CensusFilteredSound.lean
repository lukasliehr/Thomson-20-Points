import T20.CensusThinBridge
import T20.CensusFilteredReceipt
namespace T20.PackedCensus.Thin.Filtered
open T20.Hull20 CAP CAP.Enum
noncomputable section
set_option maxHeartbeats 40000
set_option maxRecDepth 800
theorem raw_eq (width w off : Nat) : Thin.geometry (Filtered.rawSized width w off)=Batch.rawSized width w off := rfl
theorem cut_eq (width dst count g n i base old mask jobs total) (D : Thin.RingData) (s r : Nat) :
    Filtered.cut width dst count g n i base old mask jobs total D s r =
    Batch.cut width dst count g n i base old mask jobs total (Thin.geometry D) s r := rfl
theorem checked_eq (width dst count n g i base old mask jobs total) (D : Thin.RingData) :
    Filtered.checkedRing width dst count n g i base old mask jobs total D =
    Batch.checkedRing width dst count n g i base old mask jobs total (Thin.geometry D) := by
  unfold Filtered.checkedRing Batch.checkedRing
  simp only [Thin.basic_eq,cut_eq]
  rfl
theorem coreAt_eq (patterns jobs total dst count n g w base old mask witness unused q good width) :
    Filtered.coreAt patterns jobs total dst count n g w base old mask witness unused q good width =
    Batch.coreAt patterns jobs total dst count n g w base old mask witness unused q good width := by
  unfold Filtered.coreAt Batch.coreAt
  simp only [Thin.layout_eq,Thin.high_eq,Thin.table_eq,Thin.read_eq,force_apply,Thin.withRing_apply,PackedCensus.withRing_eq,checked_eq,Filtered.raw_eq]

theorem core_eq (patterns jobs total dst count n g w base old mask witness unused q good) :
    Filtered.core patterns jobs total dst count n g w base old mask witness unused q good =
    Batch.core patterns jobs total dst count n g w base old mask witness unused q good := by
  unfold Filtered.core Batch.core
  have wEq : Filtered.widthAt = Batch.widthAt := rfl
  rw [wEq]
  exact congrArg (frcN (Batch.widthAt n w)) (funext fun width => coreAt_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ width)

theorem withMask_eq (patterns jobs total dst count n g w base old mask) :
    Filtered.withMask patterns jobs total dst count n g w base old mask =
    Batch.withMask patterns jobs total dst count n g w base old mask := by
  unfold Filtered.withMask Batch.withMask
  have a : @Thin.forceB = @Budget.forceB := rfl
  have b : @Thin.force3 = @Compact.force3 := rfl
  have c : Thin.allDegrees = Restriction.allDegrees := rfl
  have e : Thin.col24 = CensusAssociation.col24 := rfl
  simp only [a,b,c,e,Thin.read_eq,core_eq]

theorem base_eq (patterns jobs total centers dst count n g w base old) :
    Filtered.withBase patterns jobs total centers dst count n g w base old =
    Batch.withBase patterns jobs total centers dst count n g w base old := by
  unfold Filtered.withBase Batch.withBase
  exact congrArg (frcN _) (funext fun m => withMask_eq _ _ _ _ _ _ _ _ _ _ m)

theorem row_eq (patterns jobs total centers dst count n g w) :
    Filtered.row patterns jobs total centers dst count n g w = Batch.row patterns jobs total centers dst count n g w := by
  have a : @Thin.fromDegrees = @Budget.fromDegrees := rfl
  have b : Thin.degrees = PackedCensus.degrees := by
    funext graph k
    induction k with
    | zero => rfl
    | succ k ih => rw [Thin.degrees,PackedCensus.degrees,ih];rfl
  have c : Thin.histLanes = Budget.histLanes := by
    funext degreeWord k
    induction k with
    | zero => rfl
    | succ k ih => rw [Thin.histLanes,Budget.histLanes,ih];rfl
  unfold Filtered.row Batch.row
  rw [a,b,c]
  apply congrArg (Budget.fromDegrees _ _)
  exact funext fun base => funext fun old => base_eq _ _ _ _ _ _ _ _ _ base old

theorem bundled_eq (patterns centers dst count n g w) :
    Filtered.bundled patterns centers dst count n g w=Batch.bundled patterns centers dst count n g w := by
  have a : Thin.totalAt = Batch.totalAt := rfl
  have b : Thin.jobsAt = Batch.jobsAt := rfl
  simp only [Filtered.bundled,Batch.bundled,a,b,Thin.jobs_eq,row_eq]

theorem replay_eq (patterns centers src dst count n base size bounds bytes) :
    Filtered.replay patterns centers src dst count n base size bounds bytes =
      Batch.replay patterns centers src dst count n base size bounds bytes := by
  have a : Thin.windowMap = PackedCensus.windowMap := rfl
  unfold Filtered.replay Batch.replay
  rw [a]
  apply congrArg (PackedCensus.windowMap _ _ _ _ _)
  exact funext fun g => funext fun w => bundled_eq _ _ _ _ _ g w
theorem certified {src dst count n base size bounds bytes} (hn : n<20)
    (ok : block src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) := by
  change replay _ _ src dst count n base size bounds bytes=true at ok
  rw [replay_eq] at ok
  exact Batch.replay_sound (src:=src) (dst:=dst) (count:=count) (n:=n) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes)
    (fun n h d => Profile.empty_word n h d) (fun _ _ _ _ h => by simp at h) hn ok
theorem Covered.sound {src dst n count a b} (hn : n<20) (h : Covered src dst n count a b) : Span src dst n count a b := by
  induction h with
  | checked ok => exact certified hn ok
  | join _ _ left right => exact Span.join left right
#print axioms Covered.sound
end
end T20.PackedCensus.Thin.Filtered
