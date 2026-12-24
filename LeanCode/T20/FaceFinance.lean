import T20.FaceGramPhysical
import T20.FaceMeshBudget
open Finset
namespace T20.FaceQueue.Prices
open Harmonic Pair.Accounting Routing
noncomputable section

def price (Y : Config) (u d : Nat) (h : Fin 190) := let i := FaceLeaf0.firstV h; let j := FaceLeaf0.secondV h
  ‖Y i-Y j‖⁻¹-2*bandKernel Y rowRank (factor u d) i j
def classNo (m h : Nat) := Pair.slot m (Pair.firstLabel h) (Pair.secondLabel h)
def payment (w h : Nat) := signed64 (bytes w (8*(2+h)) 8)

private theorem frcE {α} (x : Nat) (f : Nat → α) : CAP.frcN x f=f x := rfl
private theorem price_eq (Y : Config) (u d : Nat) :
    pairs (fun i j => ‖Y i-Y j‖⁻¹-2*bandKernel Y rowRank (factor u d) i j) = ∑ h : Fin 190,price Y u d h := by
  let F := fun k : Nat => price Y u d (Fin.ofNat 190 k)
  calc
    _ = pairs (fun i j => F (Pair.rankOf i.val j.val)) := by
      unfold pairs; apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      split_ifs with ord
      · have z := Pair.endpoint_order _ _ ord
        let h := Fin.ofNat 190 (Pair.rankOf i.val j.val)
        have hv : h.val=Pair.rankOf i.val j.val := Nat.mod_eq_of_lt (rank_bound i j ord)
        have ei : FaceLeaf0.firstV h=i := Fin.ext ((congrArg Pair.firstLabel hv).trans z.1)
        have ej : FaceLeaf0.secondV h=j := Fin.ext ((congrArg Pair.secondLabel hv).trans z.2)
        change _=price Y u d h
        simp only [price,ei,ej]
      · rfl
    _ = ∑ k ∈ range 190,F k := pairs_rank F
    _ = _ := (Fin.sum_univ_eq_sum_range F 190).symm.trans (sum_congr rfl fun h _ => congrArg (price Y u d) (Fin.ext (Nat.mod_eq_of_lt h.isLt)))
theorem trace_price (u d : Nat) :
    (∑ k ∈ range 500,(trueX u d k:ℝ)^2)/64/2^36 = ∑ i : Fin 20,∑ l : Fin 6,gram (factor u d l) i i := by
  let F := fun q => (trueX u d q:ℝ)/2^21*((trueX u d q:ℝ)/2^21)
  change _ = ∑ i : Fin 20,∑ l : Fin 6,∑ a : Fin (rowRank l), F (20*(rowOff l+a.val)+i.val)
  rw [rows_layout,sum_div,sum_div]
  exact sum_congr rfl fun k _ => by dsimp [F]; ring

private theorem pair_info {mask u d w k} (h : checkPair mask u d w k=true) :
    if classNo mask k=0 then payment w k=0 else classNo mask k<12 := by
  unfold classNo payment
  simp only [checkPair,frcE,quickSlot_eq,Pair.forceInt_eq] at h
  split <;> rename_i a
  · rw [if_pos a] at h; exact beq_iff_eq.mp h
  · rw [if_neg a] at h; exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem pair_budget (Y : Config) (hy : admissible Y) (mask u d w : Nat) (dom : InMaskDomains mask Y)
    (checks : ∀ k : Fin 190,checkPair mask u d w k = true) :
    -(∑ j ∈ range 500,(trueX u d j:ℝ)^2)/64/2^36 + (∑ k : Fin 190,(payment w k:ℝ))/2^36 +
        (∑ k : Fin 190,if classNo mask k=0 then price Y u d k else 0) ≤ energy Y := by
  have pairBound (k : Fin 190) : (payment w k:ℝ)/2^36 + (if classNo mask k=0 then price Y u d k else 0) ≤ price Y u d k := by
    have q := pair_info (checks k)
    by_cases e : classNo mask k=0
    · rw [if_pos e] at q; simp [e,q]
    · rw [if_neg e] at q
      let s : Fin 12 := ⟨_,q⟩
      simp only [if_neg e,add_zero]
      exact physical_fee Y hy mask u d w dom k s rfl e (checks k)
  have all := sum_le_sum (s:=univ) fun k _ => pairBound k
  rw [sum_add_distrib,← sum_div] at all
  have budget := subtract_kernels Y hy rowRank (factor u d) _ (fun _ _ _ => le_rfl)
  rw [price_eq] at budget
  rw [neg_div,neg_div,trace_price,add_assoc]
  exact (add_le_add le_rfl all).trans budget
#print axioms pair_budget
end
end T20.FaceQueue.Prices
