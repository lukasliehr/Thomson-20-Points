import T20.CensusThinKernel
import T20.CensusIncidenceRow
namespace T20.PackedCensus.Thin
open T20.Hull20 CAP CAP.Enum
noncomputable section
set_option maxHeartbeats 35000
set_option maxRecDepth 800

def geometry (D : Thin.RingData) : PackedCensus.RingData := ⟨D.degree,D.forward,D.inverse,D.prefixes,D.replies⟩
theorem raw_eq (w off : Nat) : geometry (Thin.readMarkedRing w off)=Incidence.readMarkedRing w off := rfl
theorem basic_eq (g n i : Nat) (D : Thin.RingData) : Thin.ringBasic g n i D=PackedCensus.ringBasic g n i (geometry D) := rfl
theorem pos_eq (D : Thin.RingData) : Thin.posWord D=Incidence.posWord (geometry D) := rfl
theorem basis_eq (old : Nat) (D : Thin.RingData) (k : Nat) : Thin.basis old D k=Incidence.basis old (geometry D) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Thin.basis,Incidence.basis,ih];rfl
theorem test_eq (old b pos pat : Nat) (D : Thin.RingData) (s : Nat) : Thin.test old b pos pat D s =
    Incidence.test old b pos pat (geometry D) s := rfl
theorem one_eq (count i jobs total : Nat) (D : Thin.RingData) (s r : Nat) : Thin.matchOne count i jobs total D s r =
    Incidence.matchOne count i jobs total (geometry D) s r := rfl

theorem checked_eq (count n g i old pat jobs total : Nat) (D : Thin.RingData) :
    Thin.checkedRing count n g i old pat jobs total D = Incidence.checkedRing count n g i old pat jobs total (geometry D) := by
  unfold Thin.checkedRing Incidence.checkedRing
  simp only [basic_eq,basis_eq,pos_eq,test_eq,one_eq]
  rfl

theorem layout_eq : Thin.quickLayout = PackedCensus.quickLayout := rfl
theorem high_eq : Thin.highSkip = PackedCensus.highSkip := rfl
theorem table_eq : Thin.tableSkip = Restriction.tableSkip := rfl
theorem read_eq : Thin.readBytes = PackedCensus.readBytes := rfl
theorem withRing_apply (D : Thin.RingData) {α : Type} (F : Thin.RingData → α) : Thin.withRing D F=F D := by cases D; rfl

theorem coreAt_eq (patterns jobs total dst count n g w base old mask witness unused q good width) :
    Thin.coreAt patterns jobs total dst count n g w base old mask witness unused q good width =
    Incidence.coreAt patterns jobs total dst count n g w base old mask witness unused q good width := by
  unfold Thin.coreAt Incidence.coreAt
  simp only [layout_eq,high_eq,table_eq,read_eq,force_apply,Thin.withRing_apply,PackedCensus.withRing_eq,checked_eq,raw_eq]

theorem core_eq (patterns jobs total dst count n g w base old mask witness unused q good) :
    Thin.core patterns jobs total dst count n g w base old mask witness unused q good =
    Incidence.core patterns jobs total dst count n g w base old mask witness unused q good := by
  unfold Thin.core Incidence.core
  exact congrArg (frcN 32) (funext fun width => coreAt_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ width)

theorem withMask_eq (patterns jobs total dst count n g w base old mask) :
    Thin.withMask patterns jobs total dst count n g w base old mask =
    Incidence.withMask patterns jobs total dst count n g w base old mask := by
  unfold Thin.withMask Incidence.withMask
  have a : @Thin.forceB = @Budget.forceB := rfl
  have b : @Thin.force3 = @Compact.force3 := rfl
  have c : Thin.allDegrees = Restriction.allDegrees := rfl
  have e : Thin.col24 = CensusAssociation.col24 := rfl
  simp only [a,b,c,e,read_eq,core_eq]

theorem base_eq (patterns jobs total centers dst count n g w base old) :
    Thin.withBase patterns jobs total centers dst count n g w base old =
    Incidence.withBase patterns jobs total centers dst count n g w base old := by
  unfold Thin.withBase Incidence.withBase
  exact congrArg (frcN _) (funext fun m => withMask_eq _ _ _ _ _ _ _ _ _ _ m)

theorem row_eq (patterns jobs total centers dst count n g w) :
    Thin.row patterns jobs total centers dst count n g w = Incidence.row patterns jobs total centers dst count n g w := by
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
  unfold Thin.row Incidence.row
  rw [a,b,c]
  apply congrArg (Budget.fromDegrees _ _)
  exact funext fun base => funext fun old => base_eq _ _ _ _ _ _ _ _ _ base old

theorem sequence_eq : Thin.sequence = Net.sequence := by
  funext fs g
  induction fs generalizing g with
  | nil => rfl
  | cons f fs ih => rw [Thin.sequence,Net.sequence,force_apply,force_apply,ih]
theorem layers_eq : Thin.layers = Lanes.layers := rfl
theorem run_eq : Thin.run = Lanes.run := by
  funext n g c; unfold Thin.run Lanes.run; rw [sequence_eq,layers_eq]
theorem gather_eq : Thin.gather = Batch.gather := by
  funext base f k
  induction k with
  | zero => rfl
  | succ k ih => rw [Thin.gather,Batch.gather,ih]
theorem source_eq : Thin.source = Batch.source := rfl
theorem target_eq : Thin.target = Batch.target := rfl
theorem code_eq : Thin.code = Batch.code := rfl
theorem group_eq : Thin.groupCheck = Batch.groupCheck := by
  funext dst g n jobs base len
  unfold Thin.groupCheck Batch.groupCheck
  rw [gather_eq,source_eq,target_eq,code_eq,run_eq]
theorem jobs_eq : Thin.jobsOK = Batch.jobsOK := by
  funext dst g n js len
  unfold Thin.jobsOK Batch.jobsOK
  rw [group_eq]
  rfl

theorem bundled_eq (patterns centers dst count n g w) :
    Thin.bundled patterns centers dst count n g w=Incidence.bundled patterns centers dst count n g w := by
  have a : Thin.totalAt = Incidence.totalAt := rfl
  have b : Thin.jobsAt = Incidence.jobsAt := rfl
  simp only [Thin.bundled,Incidence.bundled,a,b,jobs_eq,row_eq]

theorem replay_eq (patterns centers src dst count n base size bounds bytes) :
    Thin.replay patterns centers src dst count n base size bounds bytes =
      Incidence.replay patterns centers src dst count n base size bounds bytes := by
  have a : Thin.windowMap = PackedCensus.windowMap := rfl
  unfold Thin.replay Incidence.replay
  rw [a]
  apply congrArg (PackedCensus.windowMap _ _ _ _ _)
  exact funext fun g => funext fun w => bundled_eq _ _ _ _ _ g w
end
end T20.PackedCensus.Thin
