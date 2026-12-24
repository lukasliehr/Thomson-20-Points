import T20.CensusTableSkip
import T20.CensusRelabelFast
namespace T20.PackedCensus.Budget
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section
def screenedRow (verify : Relabel.Verify) (dst : Nat → Nat) (count g q n witness mask : Nat) (rings : Nat → RingData) :=
  matrixLayout g q && allBelow (fun i => (highSkip n i (col24 g n) witness (degrees g 20) || Restriction.tableSkip n i (degrees g 20) mask (col24 g n) (Restriction.allDegrees n (degrees g 20))) ||
    Relabel.prunedRing verify dst count g q n i (rings i)) n

theorem covered {verify : Relabel.Verify} (sound : Relabel.Sound verify) {dst : Nat → Nat} {count g q n : Nat} {rings : Nat → RingData} {witness mask : Nat} (no : Restriction.NoCases n (graphHist g) mask) {H : AdjTable}
    (hn : n < 20) (ok : screenedRow verify dst count g q n witness mask rings = true) (split : SplitOf (laneGraph 24 g) n H)
    (hk : Census.histAllowed (n+1) (Census.histogram H) = true) :
    ∃ j < count, Same (laneGraph 24 (dst j)) H := by
  obtain ⟨hl,hrows⟩ := Bool.and_eq_true_iff.mp ok
  have eq : laneGraph 24 g = Census.edge q := funext fun a => funext fun b => eq_of_beq (Census.allPairs_sound hl a b)
  rw [eq] at split
  obtain ⟨i,u,v,C,hi,cut,rel⟩ := split
  let D := rings i.val
  have both := (allBelow_iff _ _).mp hrows i.val hi
  obtain skip | hr := Bool.or_eq_true_iff.mp both
  · obtain high | table := Bool.or_eq_true_iff.mp skip
    · exact False.elim (cannot_split hn high (by rw [eq];exact rel true) hk)
    · exact False.elim (Restriction.table_no_cut hn hi eq no table (by rw [eq];exact cut) (by rw [eq];exact rel true) hk)
  have vi : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  obtain ⟨⟨cycle,hpref⟩,hcuts⟩ := (show (Census.cycles q n i D.ring = true ∧ prefixesValid D.ring D.prefixes = true) ∧
    Relabel.prunedCuts verify dst count g n i.val D = true by simpa only [Relabel.prunedRing,vi,Bool.and_eq_true] using hr)
  simp only [Census.cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at cycle
  obtain ⟨⟨⟨⟨hp,deg⟩,dn⟩,adj⟩,step⟩ := cycle
  let perm := D.ring.order.perm hp
  have link : Link (Census.edge q) i D.ring.d perm := by
    refine ⟨dn.trans hn,fun j => ?_,(allBelow_iff _ _).mp step⟩
    change Census.edge _ _ (D.ring.order.fn j) = true ↔ _
    rw [eq_of_beq (Census.allV_sound adj j),Nat.blt_eq]
  obtain ⟨s,r,sr,rd,notEnd,iso⟩ := Census.convert_cut (R:=D.ring) link (fun _ => rfl) cut rel
  have h := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp hcuts r rd) s (by omega)
  have good : Census.legal D.ring s r = true := by simp [Census.legal,Nat.ble_eq,sr]; omega
  simp only [good,Bool.not_true,Bool.false_or,Relabel.prunedCut,CAP.frcN] at h
  have arc := arc_exact hp (dn.trans hn).le hpref (by omega : s<r) rd i
  have bounds := arc_small (s:=s) (r:=r) D.prefixes i.isLt
  have f : (vertex n).val = n := Nat.mod_eq_of_lt hn
  have cutEq := cut_exact (fresh:=vertex n) bounds.1 bounds.2 eq (fun a => (arc a).1) (fun a => (arc a).2)
  rw [f] at cutEq
  have hc : Same (laneGraph 24 (PackedCensus.cutWord g i.val n (arcWord D.prefixes s r i.val).1
      (arcWord D.prefixes s r i.val).2)) H := cutEq ▸ iso
  have allow := (graphHist_eq _).trans (histogram_invariant hc)
  split at h
  case isFalse =>
    simp only [allow,hk,Bool.not_true] at h
    contradiction
  rename_i idxBound
  exact ⟨_,Nat.blt_eq.mp idxBound,Net.same_trans (sound _ _ _ h) hc⟩
end
end T20.PackedCensus.Budget
