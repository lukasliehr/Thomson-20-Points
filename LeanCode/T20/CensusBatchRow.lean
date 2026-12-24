import T20.CensusBatchRing
import T20.CensusGapValue
import T20.CensusBudgetRow
namespace T20.PackedCensus.Batch
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
open T20.PackedCensus.Profile (SafeWord)
noncomputable section
set_option maxHeartbeats 18000
set_option maxRecDepth 600
abbrev Words := Nat → Nat → Nat → Nat
def widthAt (n w : Nat) := if Nat.blt (readBytes w (24+2*n+1) 2) 32768 then 128 else 32
def rawSized (width w off : Nat) : RingData :=
  let d := readBytes w off 1
  let plen := (20*(d+1)+7)/8
  RingData.mk d (readBytes w (off+1) 13) (readBytes w (off+14) 13) (readBytes w (off+27) plen)
    (readBytes w (off+27+plen) ((width/8)*(d*(d-1)/2)))
def coreAt (patterns : Words) (jobs total : Nat) (dst : Nat → Nat) (count n g w base old mask witness unused q : Nat) (good : Bool) (width : Nat) :=
  (quickLayout g q && Nat.beq unused 0) && allBelow (fun i =>
    (highSkip n i unused witness old || Restriction.tableSkip n i old mask unused good) ||
    frcN (readBytes w (24+2*i) 2) fun off => withRing (rawSized width w off) fun D =>
    frcN (patterns n base (CAP.slot 5 old i)) fun pat => checkedRing width dst count n g i base old pat jobs total D) n

def core (patterns : Words) (jobs total : Nat) (dst : Nat → Nat) (count n g w base old mask witness unused q : Nat) (good : Bool) :=
  frcN (widthAt n w) (coreAt patterns jobs total dst count n g w base old mask witness unused q good)

def withMask (patterns : Words) (jobs total : Nat) (dst : Nat → Nat) (count n g w base old mask : Nat) :=
  Budget.forceB (Restriction.allDegrees n old) fun good =>
    Compact.force3 (readBytes w (24+2*n) 1) (col24 g n) (readBytes w 0 24) fun witness unused q =>
      core patterns jobs total dst count n g w base old mask witness unused q good
def withBase (patterns : Words) (jobs total : Nat) (centers : Nat → Nat → Nat) (dst : Nat → Nat) (count n g w base old : Nat) :=
  frcN (centers n base) (withMask patterns jobs total dst count n g w base old)
def row (patterns : Words) (jobs total : Nat) (centers : Nat → Nat → Nat) (dst : Nat → Nat) (count n g w : Nat) :=
  Budget.fromDegrees (degrees g 20) (fun ds => Budget.histLanes ds 20) (withBase patterns jobs total centers dst count n g w)

theorem coreAt_sound {patterns : Words} (cert : ∀ n h d, SafeWord n h d (patterns n h d))
    {dst : Nat → Nat} {jobs total width : Nat} {count n g w mask witness q : Nat} (bundle : ∀ k<total, Matched dst g n jobs k) (none : Restriction.NoCases n (graphHist g) mask) (hn : n<20)
    (ok : coreAt patterns jobs total dst count n g w (graphHist g) (degrees g 20) mask witness (col24 g n) q (Restriction.allDegrees n (degrees g 20)) width=true)
    {H : AdjTable} (split : SplitOf (laneGraph 24 g) n H) (keep : Census.histAllowed (n+1) (Census.histogram H)=true) :
    ∃ j<count, Same (laneGraph 24 (dst j)) H := by
  obtain ⟨⟨hl,unused⟩,rows⟩ := (show (quickLayout g q=true ∧ Nat.beq (col24 g n) 0=true) ∧ _ by
    simpa only [coreAt,Bool.and_eq_true] using ok)
  have eq := layout_spec hl
  rw [eq] at split
  obtain ⟨i,u,v,C,hi,active,rel⟩ := split
  have atI := (allBelow_iff _ _).mp rows i.val hi
  obtain skipped|actual := Bool.or_eq_true_iff.mp atI
  · obtain high|empty := Bool.or_eq_true_iff.mp skipped
    · exact False.elim (cannot_split hn high (by rw [eq];exact rel true) keep)
    · exact False.elim (Restriction.table_no_cut hn hi eq none empty (by rw [eq];exact active) (by rw [eq];exact rel true) keep)
  · simp only [force_apply,withRing_eq] at actual
    exact from_ring hn hi eq (Nat.eq_of_beq_eq_true unused) (cert n (graphHist g) (CAP.slot 5 (degrees g 20) i.val))
      bundle actual active rel keep

theorem core_sound {patterns : Words} (cert : ∀ n h d, SafeWord n h d (patterns n h d))
    {dst : Nat → Nat} {jobs total : Nat} {count n g w mask witness q : Nat} (bundle : ∀ k<total, Matched dst g n jobs k) (none : Restriction.NoCases n (graphHist g) mask) (hn : n<20)
    (ok : core patterns jobs total dst count n g w (graphHist g) (degrees g 20) mask witness (col24 g n) q (Restriction.allDegrees n (degrees g 20))=true)
    {H : AdjTable} (split : SplitOf (laneGraph 24 g) n H) (keep : Census.histAllowed (n+1) (Census.histogram H)=true) :
    ∃ j<count, Same (laneGraph 24 (dst j)) H := by
  have v := (force_apply (widthAt n w) (coreAt patterns jobs total dst count n g w (graphHist g) (degrees g 20) mask witness (col24 g n) q
    (Restriction.allDegrees n (degrees g 20)))).symm.trans ok
  exact coreAt_sound (patterns:=patterns) (dst:=dst) (jobs:=jobs) (total:=total) (width:=widthAt n w)
    (count:=count) (n:=n) (g:=g) (w:=w) (mask:=mask) (witness:=witness) (q:=q) cert bundle none hn v split keep

theorem withMask_eq (patterns : Words) (jobs total : Nat) (dst : Nat → Nat) (count n g w base old mask : Nat) :
    withMask patterns jobs total dst count n g w base old mask =
    core patterns jobs total dst count n g w base old mask (readBytes w (24+2*n) 1) (col24 g n) (readBytes w 0 24) (Restriction.allDegrees n old) := by
  rw [withMask,Budget.forceB_eq,Compact.force3_eq]

theorem row_sound {patterns : Words} (cert : ∀ n h d, SafeWord n h d (patterns n h d))
    {centers : Nat → Nat → Nat} (valid : ∀ n h, Restriction.NoCases n h (centers n h))
    {dst : Nat → Nat} {jobs total : Nat} {count n g w : Nat} (bundle : ∀ k<total, Matched dst g n jobs k) (hn : n<20) (ok : row patterns jobs total centers dst count n g w=true)
    {H} (split : SplitOf (laneGraph 24 g) n H) (keep : Census.histAllowed (n+1) (Census.histogram H)=true) :
    ∃ k<count, Same (laneGraph 24 (dst k)) H := by
  let h := graphHist g
  let ds := degrees g 20
  let m := centers n h
  have e1 := (Budget.fromDegrees_eq ds h (fun z => Budget.histLanes z 20) (withBase patterns jobs total centers dst count n g w) (Budget.degree_hist g)).symm.trans ok
  have e2 := (force_apply m (withMask patterns jobs total dst count n g w h ds)).symm.trans e1
  have e3 := (withMask_eq patterns jobs total dst count n g w h ds m).symm.trans e2
  exact core_sound (dst:=dst) (count:=count) (n:=n) (g:=g) (w:=w) (mask:=m) (witness:=readBytes w (24+2*n) 1)
    (q:=readBytes w 0 24) cert bundle (valid n h) hn e3 split keep

def totalAt (n w : Nat) := Nat.land (readBytes w (24+2*n+1) 2) 32767
def jobsAt (n w total : Nat) := readBytes w (readBytes w (24+2*n+3) 2) (20*total)
def bundled (patterns : Words) (centers : Nat → Nat → Nat) (dst : Nat → Nat) (count n g w : Nat) :=
  frcN (totalAt n w) fun total => frcN (jobsAt n w total) fun jobs =>
  jobsOK dst g n jobs total && row patterns jobs total centers dst count n g w
theorem unpack {a : Nat} {f : Nat → Nat} {P : Nat → Nat → Bool} (h : (frcN a fun x => frcN (f x) (P x))=true) :
    P a (f a)=true := by simpa only [force_apply] using h

theorem bundled_sound {patterns : Words} (cert : ∀ n h d, SafeWord n h d (patterns n h d))
    {centers : Nat → Nat → Nat} (valid : ∀ n h, Restriction.NoCases n h (centers n h))
    {dst : Nat → Nat} {count n g w : Nat} (hn : n<20) (ok : bundled patterns centers dst count n g w=true)
    {H} (split : SplitOf (laneGraph 24 g) n H) (keep : Census.histAllowed (n+1) (Census.histogram H)=true) :
    ∃ j<count, Same (laneGraph 24 (dst j)) H := by
  let size := totalAt n w
  let js := jobsAt n w size
  have h := unpack (a:=size) (f:=jobsAt n w)
    (P:=fun len z => jobsOK dst g n z len && row patterns z len centers dst count n g w) ok
  obtain ⟨batch,work⟩ := Bool.and_eq_true_iff.mp h
  exact row_sound (patterns:=patterns) (centers:=centers) (dst:=dst) (count:=count) (n:=n) (g:=g) (w:=w)
    (jobs:=js) (total:=size) cert valid (fun j hj => all_jobs (dst:=dst) (g:=g) (n:=n) (jobs:=js) (total:=size) batch hj) hn work split keep

def replay (patterns : Words) (centers : Nat → Nat → Nat) (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  windowMap src base size bounds bytes (bundled patterns centers dst count n)
theorem replay_sound {patterns : Words} (cert : ∀ n h d, SafeWord n h d (patterns n h d))
    {centers : Nat → Nat → Nat} (valid : ∀ n h, Restriction.NoCases n h (centers n h))
    {src dst : Nat → Nat} {count n base size bounds bytes : Nat} (hn : n<20)
    (ok : replay patterns centers src dst count n base size bounds bytes=true) : Span src dst n count base (base+size) := by
  intro j lo hi H split keep
  exact bundled_sound cert valid (dst:=dst) (count:=count) (n:=n) (g:=src j) (w:=rowAt bounds bytes (j-base)) hn
    (Relabel.window_at (src:=src) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes) (f:=bundled patterns centers dst count n) ok lo hi) split keep
end
end T20.PackedCensus.Batch
