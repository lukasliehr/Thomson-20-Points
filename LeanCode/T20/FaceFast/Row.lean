import T20.FaceWidePlane
namespace T20.FaceWide.Fast
open FaceTile FaceSparse Routing
noncomputable section

def guardMask := ((CAP.ones 64 16 * (2^18-1)) <<< 45)
def goodRow (v : Nat) := ((v ^^^ (v >>> 1)) &&& guardMask) == 0
def digit (v j : Nat) := (v >>> (64*j)) &&& (2^64-1)

theorem mask : ∀ j : Fin 16, ∀ t : Fin 18,
    guardMask.testBit (64*j.val+(45+t.val)) = true := by decide +kernel

theorem digit_bound (v j : ℕ) : digit v j < 2^64 := by
  rw [digit,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem digit_bit (v j k : ℕ) (h : k<64) :
    (digit v j).testBit k = v.testBit (64*j+k) := by
  rw [digit,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,decide_eq_true h,Bool.and_true]

theorem uniform {v : ℕ} (ok : goodRow v = true) (j : Fin 16) (k : ℕ) (lo : 45 ≤ k) (hi : k<64) :
    (digit v j).testBit k = (digit v j).testBit 45 := by
  induction k,lo using Nat.le_induction with
  | base => rfl
  | succ k lo ih =>
    have hv := congrArg (fun x : ℕ => x.testBit (64*j.val+k)) (beq_iff_eq.mp ok)
    have edge : guardMask.testBit (64*j.val+k)=true := by
      have m := mask j ⟨k-45,by omega⟩
      simpa only [Nat.add_sub_of_le lo] using m
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,edge,Bool.and_true,
      Nat.zero_testBit] at hv
    rw [← ih (by omega),digit_bit _ _ _ hi,digit_bit _ _ _ (by omega)]
    rw [show 64*j.val+(k+1)=1+(64*j.val+k) by omega]
    revert hv
    cases v.testBit (64*j.val+k) <;> cases v.testBit (1+(64*j.val+k)) <;> decide

theorem tight {n : ℕ} (hn : n<2^64)
    (h : ∀ k : ℕ, 45≤k → k<64 → n.testBit k=n.testBit 45) :
    (FaceQueue.signed64 n).natAbs ≤ 2^45 := by
  have high (k : ℕ) (hk : 64≤k) : n.testBit k=false :=
    Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by decide) hk))
  cases bit : n.testBit 45 with
  | false =>
    have small : n<2^45 := by
      by_contra! large
      obtain ⟨k,a,b⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow large
      rcases lt_or_ge k 64 with lt|ge
      · rw [h k a lt,bit] at b;contradiction
      · rw [high k ge] at b;contradiction
    unfold FaceQueue.signed64
    split <;> omega
  | true =>
    have hit : n &&& ((2^19-1) <<< 45) = (2^19-1) <<< 45 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      by_cases low : 45≤k
      · by_cases hi : k<64
        · simp [h k low hi,bit]
        · simp [show ¬k-45<19 by omega]
      · simp [low]
    have z := Nat.and_le_left (n:=n) (m:=((2^19-1) <<< 45))
    rw [hit, show ((2^19-1:ℕ) <<< 45) = 2^64-2^45 by decide] at z
    unfold FaceQueue.signed64
    split <;> omega

theorem limb_eq (v : ℕ) (q : Bin) (b : Bool) :
    Sliced.limb v q b = FaceQueue.signed64 (digit v (2*q.val+b.toNat)) := by
  simp only [Sliced.limb,bytes,digit, Nat.one_shiftLeft,show 8*8=64 by decide,← mul_assoc]

theorem row_ok {v : ℕ} (h : goodRow v=true) (q : Bin) (b : Bool) :
    (Sliced.limb v q b).natAbs ≤ 2^45 := by
  have bound : 2*q.val+b.toNat < 16 := by revert q b; decide
  rw [limb_eq]
  exact tight (digit_bound ..) (uniform h ⟨_,bound⟩)

#print axioms row_ok
#print axioms uniform
#print axioms tight
end
end T20.FaceWide.Fast
