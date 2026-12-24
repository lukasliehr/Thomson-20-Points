import T20.RefPrice.Masks
namespace T20.ReferenceStage.Price.Compact
open Finset T20.Separation.Poly
noncomputable section

def cutoff (q w : ℕ) :=
  if q=5 then (w &&& mask5)==bias5 else
  if q=7 then (w &&& mask7)==bias7 else
  if q=9 then (w &&& mask9)==bias9 else false

theorem matches_word {q w : ℕ} (ok : cutoff q w=true) :
    ∃ m z, Law q m z ∧ w &&& m = z := by
  unfold cutoff at ok
  split_ifs at ok
  · subst q;exact ⟨_,_,rule5,beq_iff_eq.mp ok⟩
  · subst q;exact ⟨_,_,rule7,beq_iff_eq.mp ok⟩
  · subst q;exact ⟨_,_,rule9,beq_iff_eq.mp ok⟩

theorem slot {q w : ℕ} (ok : cutoff q w = true) {i j k : ℕ}
    (hi : i<q) (hj : j<q) (hk : k<q) (large : q ≤ i+j+k) :
    CAP.slot 128 w (i+q*(j+q*k)) = 2^111 := by
  obtain ⟨m,z,law,hz⟩ := matches_word ok
  obtain ⟨mask,fill⟩ := law ⟨k,hk⟩ ⟨j,hj⟩ ⟨i,hi⟩ large
  let a := 128*(i+q*(j+q*k))
  change (m >>> a &&& CAP.mask 128) = CAP.mask 128 at mask
  change (z >>> a &&& CAP.mask 128) = 2^111 at fill
  rw [←hz,Nat.shiftRight_and_distrib,Nat.and_assoc,mask] at fill
  exact fill

theorem truncate {q : Nat} (f : ℕ → ℕ → ℕ → ℝ)
    (zero : ∀ k < q, ∀ j < q, ∀ i < q, q ≤ i+j+k → f k j i = 0) :
    (∑ k ∈ range q, ∑ j ∈ range (q-k),∑ i ∈ range (q-k-j), f k j i) =
    ∑ k ∈ range q, ∑ j ∈ range q,∑ i ∈ range q, f k j i := by
  refine sum_congr rfl fun k h => ?_
  have hk := mem_range.mp h
  calc
    _ = ∑ j ∈ range (q-k),∑ i ∈ range q, f k j i := by
      refine sum_congr rfl fun j l => ?_
      have hj := mem_range.mp l
      refine sum_subset (range_mono (by omega)) fun i v a => ?_
      rw [mem_range] at a
      exact zero _ hk _ (by omega) _ (mem_range.mp v) (by omega)
    _ = _ := by
      refine sum_subset (range_mono (by omega)) fun j v a => ?_
      rw [mem_range] at a
      exact sum_eq_zero fun i b => zero _ hk _ (mem_range.mp v) _ (mem_range.mp b) (by omega)

#print axioms slot
#print axioms truncate
end
end T20.ReferenceStage.Price.Compact
