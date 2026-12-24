import T20.FaceAffineScatter
namespace T20.FaceBanks.Scatter
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 0
private theorem marks : ∀ (s : Fin 128) (t : Fin 18), signMask.testBit (64*s.val+(45+t.val))=true := by decide +kernel
private theorem highBounds (w : Nat) (nw : w<2^64)
    (adj : ∀ k,k<18 → w.testBit (45+k)=w.testBit (45+(k+1))) : |FaceQueue.signed64 w| ≤ 2^45 := by
  have path (k : Nat) (bound : k<19) : w.testBit 45=w.testBit (45+k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (adj _ (by omega))
  have all (k : Nat) (bound : k<19) : w.testBit (k+45)=w.testBit 63 := by
    rw [Nat.add_comm k];exact (path k bound).symm.trans (path 18 (by decide))
  have upper : w/2^45=if w.testBit 63 then (2^19-1:Nat) else 0 := by
    apply Nat.eq_of_testBit_eq;intro k
    rw [Nat.testBit_div_two_pow]
    by_cases inside : k<19
    · rw [all k inside];cases c : w.testBit 63 <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.zero_testBit,Nat.testBit_two_pow_sub_one,decide_eq_true inside]
      all_goals change (2^19-1:Nat).testBit k=true
      all_goals rw [Nat.testBit_two_pow_sub_one,decide_eq_true inside]
    · have no : w.testBit (k+45)=false := Nat.testBit_lt_two_pow (nw.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [no];cases c : w.testBit 63 <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.zero_testBit,Nat.testBit_two_pow_sub_one,decide_eq_false inside]
      all_goals change (2^19-1:Nat).testBit k=false
      all_goals rw [Nat.testBit_two_pow_sub_one,decide_eq_false inside]
  by_cases top : w.testBit 63=true
  · rw [if_pos top] at upper
    have hi : ¬w<2^63 := by omega
    rw [FaceQueue.signed64,if_neg hi,abs_le];constructor <;> omega
  · rw [if_neg top] at upper
    have lo : w<2^63 := by omega
    rw [FaceQueue.signed64,if_pos lo,abs_of_nonneg (Int.natCast_nonneg _)];omega
theorem valid_slot (r : Nat) (s : Fin 128) (ok : smallRow r=true) : |FaceQueue.signed64 (CAP.slot 64 r s.val)|≤2^45 := by
  apply highBounds _ (CAP.slot_lt _ _ _);intro k hk
  have pos (t : Nat) (ht : t<64) : (CAP.slot 64 r s.val).testBit t=r.testBit (64*s.val+t) := by
    rw [CAP.slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,decide_eq_true ht,Bool.true_and,Nat.add_comm]
  rw [pos _ (by omega),pos _ (by omega)]
  let j := 64*s.val+(45+k)
  have mark : signMask.testBit j=true := marks s ⟨k,hk⟩
  have eq : ((r ^^^ (r >>> 1)) &&& signMask)=0 := beq_iff_eq.mp ok
  have atBit := congrArg (fun v => Nat.testBit v j) eq
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,mark,Nat.zero_testBit,Bool.and_true] at atBit
  have nxt : 64*s.val+(45+(k+1))=1+j := by unfold j;omega
  rw [nxt]
  change r.testBit j=r.testBit (1+j)
  cases a : r.testBit j <;> cases b : r.testBit (1+j) <;> simp_all
#print axioms valid_slot
end
end T20.FaceBanks.Scatter
