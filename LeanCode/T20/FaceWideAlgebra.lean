import T20.FaceWidePack
namespace T20.FaceWide.Algebra
open FaceTile Finset
noncomputable section
set_option maxRecDepth 700
theorem checkpoint (v : Corner → ℤ) (bounds : ∀ c,0≤v c ∧ v c<2^step) (mask : Nat)
    (limit : mask<2^(step-88)) (ok : checkWord (join v) (repeated mask)=true) (c : Corner) :
    checkWord (v c) mask=true := by
  let digits (j : Nat) := (v (Fin.ofNat 8 j)).toNat
  have mem (j : Nat) (_ : j<8) : digits j<2^step := by
    change (v _).toNat < _
    apply (Int.toNat_lt (bounds _).1).mpr
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (bounds (Fin.ofNat 8 j)).2
  have rep := pack_join v (fun j => (bounds j).1)
  have dive : (join v).toNat=CAP.packSum step 8 digits := by rw [rep];rfl
  have val : CAP.slot step (join v).toNat c.val=(v c).toNat := by
    rw [dive,CAP.slot_packSum _ _ _ mem _ c.isLt];exact congrArg (fun u => (v u).toNat) (Fin.ext (Nat.mod_eq_of_lt c.isLt))
  have small : mask<2^step := limit.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have entry : CAP.slot step (repeated mask) c.val=mask := by rw [repeat_pack,CAP.slot_packSum _ _ _ (fun _ _ => small) _ c.isLt]
  have bit {a k : Nat} (hk : k<step) : (CAP.slot step a c.val).testBit k=a.testBit (step*c.val+k) := by
    rw [CAP.slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,decide_eq_true hk,Bool.true_and,Nat.add_comm]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (bounds c).1,beq_iff_eq.mpr ?_⟩
  apply Nat.eq_of_testBit_eq;intro k
  rw [Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases hit : mask.testBit k=true
  · have kl : k<step-88 := by
      by_contra! no
      exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (limit.trans_le (Nat.pow_le_pow_right (by decide) no))).symm.trans hit)
    have ks : k<step := by omega
    have upper : 88+k<step := by
      have sz : 88≤step := by decide
      omega
    have lifted : (repeated mask).testBit (step*c.val+k)=true := by rw [←bit ks,entry];exact hit
    have mark := congrArg (fun a => Nat.testBit a (step*c.val+k)) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2)
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,lifted,Bool.and_true] at mark
    rw [←val,bit upper,hit,Bool.and_true]
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using mark
  · simp [Bool.eq_false_iff.mpr hit]
#print axioms checkpoint
end
end T20.FaceWide.Algebra
