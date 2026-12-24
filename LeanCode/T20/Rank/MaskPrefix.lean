import T20.Rank.MaskWalk
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

def partialMask (a : Axis) (n : Fin 9) : ℕ :=
  ![![0x0,0xffffffffffffffff,0xffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
    ![0x0,0xff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff,0xffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff,0xffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff0000000000ffffff,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff,0xffffffffff000000ffffffffff000000ffffffffff000000ffffffffff000000ffffffffff000000ffffffffff000000ffffffffff000000ffffffffff,0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff,0xffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
    ![0x0,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101,0x3030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303,0x7070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,0x1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f,0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f,0x7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]] a n

def upto (a : Axis) (n : ℕ) := partialMask a ⟨min n 8, by omega⟩

def clipped (c : Cuts) (s : ℕ) (p : Position) (a : Axis) :=
  let o := origin p a * 8
  upto a ((2*c.high a+s-1)/s - o) &&&
    ((2^512-1) ^^^ upto a (2*c.low a/s - o))

set_option maxHeartbeats 0 in
theorem mask_correct : ∀ a : Axis, ∀ n : Fin 9,
    partialMask a n < 2^512 ∧ ∀ j : Lane,
    (partialMask a n).testBit j.val = decide ((index j a).val < n.val) := by decide +kernel

theorem upto_at (a : Axis) (n : ℕ) (j : Lane) :
    (upto a n).testBit j.val = decide ((index j a).val < n) := by
  rw [upto,(mask_correct _ _).2]
  simp only [lt_min_iff]
  simp [(index j a).isLt]

theorem clipped_at (c : Cuts) {s : ℕ} (hs : 0 < s) (p : Position) (a : Axis) (j : Lane) :
    (clipped c s p a).testBit j.val = true ↔ axisFits c s p a (index j a) = true := by
  have lo := Nat.div_lt_iff_lt_mul hs (x:=2*c.low a) (y:=origin p a*8 + (index j a).val+1)
  have hi := Nat.div_lt_iff_lt_mul hs (x:=2*c.high a+s-1) (y:=origin p a*8 + (index j a).val+1)
  simp only [clipped,Nat.testBit_and,Nat.testBit_xor,upto_at,Nat.testBit_two_pow_sub_one,
    decide_eq_true j.isLt,Bool.true_xor,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not,axisFits]
  rw [Nat.succ_mul (origin p a*8 + (index j a).val) s] at lo hi ⊢
  omega

#print axioms clipped_at
end
end T20.Rank.Traverse
