import T20.CensusRelabel
import T20.CensusDeltaReject
import T20.CensusSelective
namespace T20.PackedCensus.Relabel
open T20.Hull20 CAP CAP.Enum
noncomputable section
set_option maxHeartbeats 45000
def efficientCut (verify : Verify) (dst : Nat → Nat) (count g n i base old : Nat) (D : RingData) (s r : Nat) :=
  let arc := arcWord D.prefixes s r i
  frcN arc.1 fun moved => frcN arc.2 fun near =>
  frcN (CAP.slot 128 D.replies (tri r s)) fun w =>
  frcN (w &&& 1048575) fun j =>
    if Nat.blt j count then frcN (cutWord g i n moved near) fun child => verify child (dst j) (w >>> 20)
    else if Nat.blt i 20 && Nat.blt n 20 then
      compactReject (n+1) g moved near base old (w >>> 20) (vertex i) (vertex n)
        (vertex (digit D.forward s)) (vertex (digit D.forward r))
    else frcN (cutWord g i n moved near) fun child => reject (n+1) child (w >>> 20)

theorem efficientCut_eq (verify : Verify) (dst : Nat → Nat) (count g n i : Nat) (D : RingData) (s r : Nat) :
    efficientCut verify dst count g n i (graphHist g) (degrees g 20) D s r = prunedCut verify dst count g n i D s r := by
  simp only [efficientCut,prunedCut,force_apply,compactReject_eq,reject_eq]
  split
  · rfl
  · split
    · rename_i bound
      obtain ⟨hi,hn⟩ := Bool.and_eq_true_iff.mp bound
      simp only [vertex,Nat.mod_eq_of_lt (Nat.blt_eq.mp hi),Nat.mod_eq_of_lt (Nat.blt_eq.mp hn)]
    · rfl

def efficientRing (verify : Verify) (dst : Nat → Nat) (count g q n i base old : Nat) (D : RingData) :=
  Census.cycles q n (vertex i) D.ring && prefixesValid D.ring D.prefixes &&
  allBelow (fun r => allBelow (fun s => !(Census.legal D.ring s r) || efficientCut verify dst count g n i base old D s r) r) D.degree

theorem efficientRing_eq (verify : Verify) (dst : Nat → Nat) (count g q n i : Nat) (D : RingData) :
    efficientRing verify dst count g q n i (graphHist g) (degrees g 20) D = prunedRing verify dst count g q n i D := by
  simp only [efficientRing,prunedRing,prunedCuts,efficientCut_eq]

def onRing (verify : Verify) (dst : Nat → Nat) (count n g w base old : Nat) :=
  collectRow g w n (fun q i r => efficientRing verify dst count g q n i base old r)

def fastRow (verify : Verify) (dst : Nat → Nat) (count n g w : Nat) :=
  force2 (fastRows g 20) (degrees g 20) (onRing verify dst count n g w)
def plainRow (verify : Verify) (dst : Nat → Nat) (count n g w : Nat) :=
  collectRow g w n (fun q i r => prunedRing verify dst count g q n i r)

theorem ringContext_eq (verify : Verify) (dst : Nat → Nat) (count n g w : Nat) :
    onRing verify dst count n g w (graphHist g) (degrees g 20) = plainRow verify dst count n g w :=
  congrArg (collectRow g w n) (funext fun q => funext fun i => funext fun r => efficientRing_eq verify dst count g q n i r)
theorem fastRow_eq (verify : Verify) (dst : Nat → Nat) (count n g w : Nat) :
    fastRow verify dst count n g w = plainRow verify dst count n g w :=
  (force2_congr (fastRows g 20) (degrees g 20) (graphHist g) (onRing verify dst count n g w) (fastRows_eq g 20)).trans
    (ringContext_eq verify dst count n g w)

theorem plain_sound {verify : Verify} (ok : Sound verify) {dst : Nat → Nat} {count n g w : Nat} (hn : n < 20)
    (h : plainRow verify dst count n g w=true) {H} (split : SplitOf (T20.CensusAssociation.laneGraph 24 g) n H)
    (keep : Census.histAllowed (n+1) (Census.histogram H)=true) :
    ∃ k < count, Same (T20.CensusAssociation.laneGraph 24 (dst k)) H := by
  apply coveredPruned (q:=readBytes w 0 24) (rings:=fun i => rawRing w (readBytes w (24+2*i) 2)) ok hn _ split keep
  simpa only [plainRow,collectRow,force_apply,withRing_eq,prunedRow] using h

def block (verify : Verify) (src dst : Nat → Nat) (count n base size bounds bytes : Nat) :=
  windowMap src base size bounds bytes (fastRow verify dst count n)

theorem window_at {src : Nat → Nat} {base size bounds bytes : Nat} {f : Nat → Nat → Bool}
    (ok : windowMap src base size bounds bytes f = true) {j : Nat} (lo : base ≤ j) (hi : j < base+size) :
    f (src j) (rowAt bounds bytes (j-base)) = true := by
  unfold windowMap at ok
  have h := (allBelow_iff _ _).mp ok (j-base) (by omega)
  simpa only [force_apply,show base+(j-base)=j by omega] using h

theorem toSpan {verify : Verify} (sound : Sound verify) {src dst : Nat → Nat} {count n base size bounds bytes : Nat}
    (hn : n < 20) (ok : block verify src dst count n base size bounds bytes = true) :
    Span src dst n count base (base+size) := by
  intro j lo hi H split keep
  let w := rowAt bounds bytes (j-base)
  have h : fastRow verify dst count n (src j) w = true :=
    window_at (src:=src) (base:=base) (size:=size) (bounds:=bounds) (bytes:=bytes)
      (f:=fastRow verify dst count n) ok lo hi
  exact plain_sound (dst:=dst) (count:=count) (n:=n) (g:=src j) (w:=w) sound hn
    ((fastRow_eq verify dst count n (src j) w).symm.trans h) split keep

def switchMatch (g t code : Nat) := Nat.beq (Net.permuted g code) t
theorem switch_sound (s : Net.Stages) : Sound switchMatch := by
  intro g t c h
  rw [←Nat.eq_of_beq_eq_true h]
  exact s.complete c g
end
end T20.PackedCensus.Relabel
