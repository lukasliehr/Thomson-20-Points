import T20.FaceFast.Row
namespace T20.FaceWide.Fast
open FaceTile FaceSparse
noncomputable section

theorem xor_small {n : ℕ} (h : n < 2^63) : n ^^^ 2^63 = 2^63+n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  rcases lt_trichotomy i 63 with lt|eq|gt
  · rw [Nat.testBit_two_pow_add_gt lt]; simp [lt.ne']
  · subst i
    rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow h]
    decide
  · have b : 2^63+n < 2^i :=
      lt_of_lt_of_le (by omega : 2^63+n < (2:ℕ)^64) (Nat.pow_le_pow_right (by decide) gt)
    rw [Nat.testBit_lt_two_pow b,Nat.testBit_lt_two_pow (show n<2^i by omega)]
    simp [gt.ne]

theorem flip_sign {n : ℕ} (h : n < 2^64) :
    ((n ^^^ 2^63:ℕ):ℤ) - 2^63 = FaceQueue.signed64 n := by
  unfold FaceQueue.signed64
  split
  · rename_i low
    rw [xor_small low]
    omega
  · have low : n-2^63<2^63 := by omega
    have high : (n-2^63) ^^^ 2^63 = n := by rw [xor_small low];omega
    have eq : n ^^^ 2^63=n-2^63 := by
      calc
        _ = ((n-2^63) ^^^ 2^63) ^^^ 2^63 := by rw [high]
        _ = _ := by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    rw [eq];omega

def rebase (v : Nat) (b : Bool) :=
  (v >>> (if b then 64 else 0)) ^^^ ((CAP.ones 128 8) <<< 63)
def atOffset (x : Nat) (q : Bin) := (x >>> (128*q.val)) &&& 18446744073709551615

theorem at_rebase (v : ℕ) (q : Bin) (b : Bool) :
    (atOffset (rebase v b) q:ℤ)-2^63 = Sliced.limb v q b := by
  have one : ∀ i : Bin, (((CAP.ones 128 8) <<< 63) >>> (128*i.val)) &&& 18446744073709551615 = 2^63 := by
    decide +kernel
  have off : (if b then 64 else 0)+128*q.val = 64*(2*q.val+b.toNat) := by
    revert q b;decide
  rw [limb_eq,←flip_sign (digit_bound ..),atOffset,rebase,Nat.shiftRight_xor_distrib,
    Nat.and_xor_distrib_right,one,←Nat.shiftRight_add,off]
  rfl

#print axioms at_rebase
end
end T20.FaceWide.Fast
