import T20.RoutingAccess
import T20.PairSlotGeometry
import CAP.Core.PackedLemmas
namespace T20.Pair
open T20.Routing

def rowsOK (b : Block) : Bool :=
  let n := 20*b.size
  b.masks < (1 <<< (32*n)) && (b.masks &&& ((2^32-2^20)*CAP.ones 32 n) == 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem archive_rows : addressed.all (fun a => rowsOK a.block) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem fits_at (a : Addressed) (ha : a ∈ addressed) (i : Nat) (hi : i<a.block.size) :
    FitsRows (bytes a.block.masks (80*i) 80) := by
  have ok := List.all_eq_true.mp archive_rows a ha
  let b := a.block
  let n := 20*b.size
  have pair : b.masks < 2^(32*n) ∧ b.masks &&& ((2^32-2^20)*CAP.ones 32 n) = 0 := by
    simpa only [rowsOK,Nat.one_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using ok
  have hs := CAP.slots_lt_of_and_hi 32 20 n (CAP.slot 32 b.masks) (by decide)
    (fun j _ => CAP.slot_lt _ _ _) (by rw [CAP.packSum_slot _ _ _ pair.1,← CAP.ones_eq 32 n (by decide)]; exact pair.2)
  intro j
  have hj : 20*i+j.val<n := by dsimp [n,b]; have := j.isLt; omega
  have he : adj (bytes b.masks (80*i) 80) j = CAP.slot 32 b.masks (20*i+j.val) := by
    unfold adj bytes
    simp only [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
    rw [show 8*(80*i)=32*(20*i) by omega,show 8*(4*j.val)=32*j.val by omega]
    exact (CAP.slot_eq 32 ((b.masks/2^(32*(20*i)))%2^(32*20)) j.val).symm.trans ((CAP.slot_mod 32 _ 20 _ j.isLt).trans (CAP.slot_div 32 _ _ _))
  exact he ▸ hs _ hj
#print axioms fits_at
end T20.Pair
