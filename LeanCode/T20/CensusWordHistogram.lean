import T20.CensusPackedLevel
import T20.CensusHistComplete
namespace T20.PackedCensus
open T20.Hull20 CAP T20.CensusAssociation Finset
noncomputable section

def bitsBelow (m : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => bitsBelow m k + (m.testBit k).toNat

def pop (m : Nat) := bitsBelow m 20
def unitOrZero (d : Nat) := if d = 0 then 0 else Census.degUnit d
def sumRows (g : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => sumRows g i + unitOrZero (pop (CAP.slot 24 g i))
def graphHist (g : Nat) := sumRows g 20

theorem bitsBelow_sum (m n : Nat) : bitsBelow m n = ∑ k ∈ range n, (m.testBit k).toNat := by
  induction n with
  | zero => simp [bitsBelow]
  | succ n ih => rw [bitsBelow,ih,sum_range_succ]

theorem pop_degree (g : Nat) (i : Vertex) : pop (CAP.slot 24 g i.val) = Census.degree (laneGraph 24 g) i := by
  rw [pop,bitsBelow_sum,← Fin.sum_univ_eq_sum_range]
  have e (j : Vertex) : ((CAP.slot 24 g i.val).testBit j.val).toNat = ((laneGraph 24 g) i j).toNat :=
    congrArg Bool.toNat (cap_slot_bit (by have := j.isLt; omega))
  simp_rw [e]
  rw [Census.degree,←inter_univ (hood _ i),hood_card]

theorem sumRows_sum (g n : Nat) : sumRows g n = ∑ k ∈ range n, unitOrZero (pop (CAP.slot 24 g k)) := by
  induction n with
  | zero => simp [sumRows]
  | succ n ih => rw [sumRows,ih,sum_range_succ]

theorem graphHist_eq (g : Nat) : graphHist g = Census.histogram (laneGraph 24 g) := by
  classical
  rw [graphHist,sumRows_sum,← Fin.sum_univ_eq_sum_range]
  simp_rw [pop_degree]
  unfold Census.histogram Census.degreeSum support
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  have e : Census.degree (laneGraph 24 g) i ≠ 0 ↔ ∃ j, laneGraph 24 g i j = true := by
    simp [Census.degree,hood,Finset.card_ne_zero]
  by_cases m : Census.degree (laneGraph 24 g) i = 0
  · simp [unitOrZero,m,mt e.mpr (not_not.mpr m)]
  · simp [unitOrZero,m,e.mp m]

theorem histogram_invariant {G H : AdjTable} (h : Same G H) : Census.histogram G = Census.histogram H := by
  classical
  obtain ⟨p,hp⟩ := h
  have deg (i : Vertex) : Census.degree G i = Census.degree H (p i) := by
    apply Finset.card_bij (fun j _ => p j) (fun j hj => hood_mem.mpr ((hp _ _).symm.trans (hood_mem.mp hj)))
      (fun _ _ _ _ eq => p.injective eq)
    intro j hj
    exact ⟨p.symm j,hood_mem.mpr (by simpa [hp] using hood_mem.mp hj),p.apply_symm_apply _⟩
  unfold Census.histogram Census.degreeSum
  apply Finset.sum_bij (fun j _ => p j) (fun i hi => (matches_support hp i).mp hi)
    (fun _ _ _ _ eq => p.injective eq)
  · intro j hj
    exact ⟨p.symm j,(matches_support hp _).mpr (by simpa using hj),p.apply_symm_apply _⟩
  · intro i hi; rw [deg]
end
end T20.PackedCensus
