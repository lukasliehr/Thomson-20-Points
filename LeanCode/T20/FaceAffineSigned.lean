import T20.FaceAffinePacked
namespace T20.FaceBanks.Scatter
open Finset Routing
noncomputable section
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
theorem signed_value (w : Nat) (h : w<2^64) :
    (w:ℤ)-((w.testBit 63).toNat:ℤ)*2^64=FaceQueue.signed64 w := by
  by_cases pos : w<2^63
  · rw [FaceQueue.signed64,if_pos pos,Nat.testBit_lt_two_pow pos];simp
  · have hit : w.testBit 63=true := by rw [Nat.testBit_eq_decide_div_mod_eq];apply decide_eq_true;omega
    rw [FaceQueue.signed64,if_neg pos,hit];simp
theorem field_eq (r q : Nat) (b : Bool) : FaceQueue.signed64 (field64 r b q)=Sliced.field r q b := by
  apply congrArg FaceQueue.signed64
  change ((r >>> (64*(2*q+b.toNat))) &&& ((1 <<< 64)-1))=_
  unfold bytes
  rw [show 8*(8*(2*q+b.toNat))=64*(2*q+b.toNat) by omega]
theorem packed64 (r : Nat) (b : Bool) : pack r b=FaceControl.endpoints 64 (Sliced.field r) b := by
  simp only [pack,frcE]
  rw [signBits,scatter_eq]
  simp only [CAP.packSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.shiftLeft_eq,FaceControl.endpoints,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl;intro q _
  have eq := signed_value (field64 r b q) (CAP.slot_lt 64 r (2*q+b.toNat))
  rw [field_eq] at eq
  rw [←eq]
  ring
theorem row_limit (w start n : Nat) : bytes w start (16*n)<2^(128*n) := by
  unfold bytes
  rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,show 8*(16*n)=128*n by omega]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem packed (r n : Nat) (hn : n≤64) (hr : r<2^(128*n)) (b : Bool) :
    pack r b=FaceControl.endpoints n (Sliced.field r) b := by
  rw [packed64]
  unfold FaceControl.endpoints
  symm
  apply sum_subset (range_mono hn)
  intro q _ outside
  have beyond : n≤q := Nat.le_of_not_gt (fun h => outside (mem_range.mpr h))
  have cap : r<2^(64*(2*q+b.toNat)) := hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [←field_eq,field64,CAP.slot_eq,Nat.div_eq_of_lt cap,Nat.zero_mod]
  simp only [FaceQueue.signed64,if_pos (by decide : 0<2^63),Int.natCast_zero,zero_mul]
#print axioms packed
end
end T20.FaceBanks.Scatter
