import T20.Rank.MaskPrefix
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
theorem bound_bits : ∀ a : Axis, ∀ q : Bin, bits a q < 2^512 := by decide +kernel

theorem band_spec (c : Cuts) (s : ℕ) (p : Position) (a : Axis) (k : ℕ)
    (live : (band c s p a).testBit k = true) :
    ∃ q, axisFits c s p a q=true ∧ (bits a q).testBit k = true := by
  have get (F : ℕ → ℕ) (n : ℕ) (ok : (rangeOr F n).testBit k=true) :
      ∃ j, (F j).testBit k=true := by
    induction n with
    | zero => simp [rangeOr] at ok
    | succ n ih =>
      rw [rangeOr,Nat.testBit_or,Bool.or_eq_true_iff] at ok
      exact ok.elim ih (fun m => ⟨_,m⟩)
  unfold band at live
  obtain ⟨j,h⟩ := get _ _ live
  dsimp only at h
  split at h
  · rename_i eq; exact ⟨_,eq,h⟩
  · simp at h

theorem clipped_eq (c : Cuts) {s : ℕ} (hs : 0<s) (p : Position) (a : Axis) :
    clipped c s p a = band c s p a := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 512
  · let j : Lane := ⟨k,hk⟩
    apply Bool.eq_iff_iff.mpr
    change (clipped c s p a).testBit j.val = true ↔ (band c s p a).testBit j.val = true
    rw [clipped_at _ hs]
    refine ⟨fun hit => band_in hit,?_⟩
    intro paid
    obtain ⟨q,hit,bit⟩ := band_spec _ _ _ _ _ paid
    rw [bits_at,decide_eq_true_eq] at bit
    rwa [bit]
  · have ub : (2:ℕ)^512 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have z : (clipped c s p a).testBit k = false := by
      apply Nat.testBit_eq_false_of_lt
      exact (Nat.and_le_left.trans_lt (mask_correct _ _).1).trans_le ub
    rw [z]
    symm
    apply Bool.eq_false_iff.mpr
    intro live
    obtain ⟨q,_,v⟩ := band_spec _ _ _ _ _ live
    rw [Nat.testBit_eq_false_of_lt ((bound_bits a q).trans_le ub)] at v
    exact Bool.false_ne_true v

def batch (need : ℕ) (c : Cuts) (s : ℕ) (p : Position) :=
  need &&& clipped c s p 0 &&& clipped c s p 1 &&& clipped c s p 2

theorem batch_eq (need : ℕ) (c : Cuts) (s : ℕ) (hs : 0<s) (p : Position) :
    batch need c s p = work need c s p := by simp only [batch,work,clipped_eq c hs]

def visit (c : Cuts) (M : Atlas) : Nat → Nat → Position → Nat → Bool
  | 0,d,p,need => need == 0 ||
      contained (batch need c 1 p) (M d p).ready
  | k+1,d,p,need =>
    need == 0 ||
    (let live := batch need c (2^(k+1)) p
     live == 0 ||
     let v := M d p
     contained live (v.ready ||| v.divide) &&
       (v.divide == 0 || FaceEnum.all (fun o =>
         visit c M k (d+1) (nextPos p o) (QuickWalk.next v.divide o))))


theorem visit_eq (c : Cuts) (M : Atlas) (k d : Nat) (p : Position) (need : Nat) :
    visit c M k d p need = walk c M k d p need := by
  induction k generalizing p need d with
  | zero => simp only [visit,walk,batch_eq _ _ _ Nat.one_pos]
  | succ k ih =>
    simp only [visit,walk,batch_eq _ _ _ (Nat.two_pow_pos _),ih]

#print axioms visit_eq
end
end T20.Rank.Traverse
