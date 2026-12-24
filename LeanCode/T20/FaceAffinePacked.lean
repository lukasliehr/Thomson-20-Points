import T20.FaceAffineBits
namespace T20.FaceBanks.Scatter
open FaceTile
noncomputable section
set_option maxRecDepth 1500
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
theorem bitSlot {w : Nat} (v q k : Nat) (hk : k<w) : (CAP.slot w v q).testBit k = v.testBit (w*q+k) := by
  rw [CAP.slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,decide_eq_true hk,Bool.true_and,Nat.add_comm]
theorem sumBit {w n : Nat} (f : Nat → Nat) (hf : ∀ q,q<n → f q<2^w) (q b : Nat) (hq : q<n) (hb : b<w) :
    (CAP.packSum w n f).testBit (w*q+b)=(f q).testBit b := by rw [←bitSlot _ _ _ hb,CAP.slot_packSum _ _ _ hf _ hq]
theorem wordEq (a b : Nat) (ha : ∀ j,560*64≤j → a.testBit j=false) (hb : b<2^(560*64))
    (each : ∀ q : Fin 64,∀ k : Fin 560, a.testBit (560*q.val+k.val)=b.testBit (560*q.val+k.val)) : a=b := by
  apply Nat.eq_of_testBit_eq;intro j
  by_cases h : j<560*64
  · let q : Fin 64 := ⟨j/560,by omega⟩
    let k : Fin 560 := ⟨j%560,Nat.mod_lt _ (by decide)⟩
    simpa only [q,k,Nat.div_add_mod] using each q k
  · rw [ha j (Nat.le_of_not_gt h)]
    exact (Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))).symm
def field64 (r : Nat) (b : Bool) (q : Nat) := CAP.slot 64 r (2*q+b.toNat)
theorem scatter_eq (r : Nat) (b : Bool) : run (r >>> (64*b.toNat)) 6=CAP.packSum 560 64 (field64 r b) := by
  have bound (q : Nat) (_ : q<64) : field64 r b q<2^560 :=
    (CAP.slot_lt 64 r (2*q+b.toNat)).trans_le (Nat.pow_le_pow_right (by decide) (by decide : 64≤560))
  refine wordEq _ _ ?_ (CAP.packSum_lt _ _ _ bound) ?_
  · intro j hj
    have lim : (stages 5).low<2^(560*64) ∧ (stages 5).high<2^(560*64) := by decide +kernel
    have no (x : Nat) (h : x<2^(560*64)) := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) hj))
    change (Octants.mix (stages 5) (run _ 5)).testBit j=false
    simp only [Octants.mix,Nat.testBit_or,Nat.testBit_and,no _ lim.1,no _ lim.2,Bool.and_false,Bool.or_false]
  · intro q k
    rw [bits_at,back_to_input q _ k.isLt,sumBit _ bound _ _ q.isLt k.isLt]
    by_cases small : k.val<64
    · rw [target,if_pos small,Octants.read,Nat.testBit_shiftRight,field64,bitSlot _ _ _ small]
      congr 1;omega
    · rw [target,if_neg small,Octants.read]
      exact (Nat.testBit_lt_two_pow ((CAP.slot_lt 64 r (2*q.val+b.toNat)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt small)))).symm
theorem ones_eq : ones=CAP.packSum 560 64 (fun _ => 1) := by decide +kernel
theorem signBits (r : Nat) (b : Bool) :
    ((run (r >>> (64*b.toNat)) 6 >>> 63) &&& ones) = CAP.packSum 560 64 (fun q => ((field64 r b q).testBit 63).toNat) := by
  let f := field64 r b
  have fits (q : Nat) (_ : q<64) : f q<2^560 :=
    (CAP.slot_lt 64 r (2*q+b.toNat)).trans_le (Nat.pow_le_pow_right (by decide) (by decide : 64≤560))
  have low (q : Nat) (_ : q<64) : ((f q).testBit 63).toNat<2^560 := by cases h : (f q).testBit 63 <;> decide
  have one (_ : Nat) (_ : True) : 1<2^(560:Nat) := by decide
  rw [scatter_eq,ones_eq]
  refine wordEq _ _ ?_ (CAP.packSum_lt _ _ _ low) ?_
  · intro j hj
    have w := CAP.packSum_lt 560 64 (fun _ => 1) (fun _ _ => one 0 trivial)
    simp only [Nat.testBit_and,Nat.testBit_lt_two_pow (w.trans_le (Nat.pow_le_pow_right (by decide) hj)),Bool.and_false]
  · intro q k
    rw [Nat.testBit_and,sumBit _ (fun _ _ => one 0 trivial) _ _ q.isLt k.isLt,sumBit _ low _ _ q.isLt k.isLt]
    by_cases zero : k.val=0
    · rw [zero,Nat.add_zero,Nat.testBit_shiftRight,Nat.add_comm 63,sumBit _ fits _ _ q.isLt (by decide : 63<560)]
      cases e : (f q.val).testBit 63 <;> simp_all [f]
    · have nk : 1≤k.val := by omega
      have upper : ((f q.val).testBit 63).toNat<2^k.val := by
        cases h : (f q.val).testBit 63
        · exact Nat.two_pow_pos _
        · exact (by decide : 1<2^1).trans_le (Nat.pow_le_pow_right (by decide) nk)
      simp only [Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr zero |> Bool.eq_false_iff.mpr,Bool.and_false,Nat.testBit_lt_two_pow upper]
#print axioms signBits
end
end T20.FaceBanks.Scatter
