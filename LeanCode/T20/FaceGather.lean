import T20.FaceTileSourceRows
import Mathlib.Data.Nat.ModEq
namespace T20.FaceTile.Gather
set_option maxRecDepth 100000
open Finset
noncomputable section
def loMask := 2^32-1
def modulus (s : Nat) := 2^(s-96)-1
def windowMask (s : Nat) := CAP.packSum s 4 (fun _ => loMask)
def gather4 (s x : Nat) := ((x%(2^(4*s))) &&& windowMask s) % modulus s
def digit (s x k : Nat) := CAP.slot s x k &&& loMask

private theorem admissible (s : Nat) (hs : s=512 ∨ s=608) :
    (2^32:Nat) ≤ 2^s ∧ 2^384 ≤ modulus s ∧ (2^s : Nat) ≡ 2^96 [MOD modulus s] := by rcases hs with rfl|rfl <;> decide +kernel
private theorem mask_bound : loMask < 2^32 := by decide
theorem digit_bound (s x j : Nat) : digit s x j < 2^32 := Nat.and_le_right.trans_lt mask_bound
private theorem lowSlot (n w x j : Nat) (hj : j<n) : CAP.slot w (x%2^(n*w)) j = CAP.slot w x j := by
  have e := FaceTile.window_slot x w 0 n j hj
  simpa only [FaceTile.window,Nat.zero_mul,Nat.mul_zero,Nat.shiftRight_zero,Nat.zero_add,Nat.mul_comm n w] using e
theorem gather_true (s x : Nat) (hs : s=512 ∨ s=608) : gather4 s x = CAP.packSum 96 4 (digit s x) := by
  have val := admissible _ hs
  have rep : ((x%2^(4*s)) &&& windowMask s) = CAP.packSum s 4 (digit s x) := by
    rw [windowMask,← CAP.packSum_slot s 4 (x%2^(4*s)) (by rw [Nat.mul_comm s 4];exact Nat.mod_lt _ (by positivity)),CAP.packSum_and]
    · exact CAP.packSum_congr s 4 fun i hi => by rw [lowSlot _ _ _ _ hi]; rfl
    · exact fun _ _ => CAP.slot_lt .. 
    · exact fun _ _ => mask_bound.trans_le val.1
  have congru (n : Nat) : CAP.packSum s n (digit s x) ≡ CAP.packSum 96 n (digit s x) [MOD modulus s] := by
    induction n with
    | zero => simp only [CAP.packSum_zero]; rfl
    | succ n ih =>
      unfold CAP.packSum at *
      rw [sum_range_succ,sum_range_succ]
      apply ih.add
      rw [pow_mul,pow_mul]
      exact Nat.ModEq.mul_left _ (val.2.2.pow n)
  have lim : CAP.packSum 96 4 (digit s x)<modulus s :=
    (CAP.packSum_lt 96 4 _ (fun i _ => (digit_bound s x i).trans_le (by decide))).trans_le val.2.1
  rw [gather4,rep,show CAP.packSum s 4 (digit s x)%modulus s=CAP.packSum 96 4 (digit s x)%modulus s from congru 4,Nat.mod_eq_of_lt lim]

def gather8 (s x : Nat) := gather4 s x + (gather4 s (x >>> (4*s)) <<< 384)
theorem read (s x : Nat) (hs : s=512 ∨ s=608) (j : Fin 8) : CAP.slot 96 (gather8 s x) j.val=digit s x j.val := by
  have vals (i k : Nat) (hi : i<4) : digit s (x >>> (4*s)) i=digit s x (i+4) := by
    unfold digit
    rw [CAP.slot_eq,CAP.slot_eq,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add,Nat.mul_add,Nat.mul_comm 4 s,Nat.add_comm]
  have bound (x i : Nat) : digit s x i < 2^96 := (digit_bound _ _ _).trans_le (by decide)
  let lo := gather4 s x
  let hi := gather4 s (x >>> (4*s))
  have small : lo < 2^(96*4) := by
    change gather4 s x < _
    rw [gather_true s x hs]
    exact CAP.packSum_lt 96 4 _ fun k _ => bound x k
  change CAP.slot 96 (lo+(hi <<< 384)) j.val = _
  rw [Nat.shiftLeft_eq]
  by_cases under : j.val<4
  · rw [CAP.slot_add_mul_lo 96 4 lo hi j.val small under]
    change CAP.slot 96 (gather4 s x) j.val = _
    rw [gather_true s x hs]
    exact CAP.slot_packSum 96 4 _ (fun k _ => bound x k) _ under
  · let k := j.val-4
    have hk : k<4 := by dsimp [k]; omega
    have atJ : j.val=4+k := by dsimp [k]; omega
    conv_lhs => rw [atJ,CAP.slot_add_mul_hi 96 4 lo hi k small]
    change CAP.slot 96 (gather4 s (x >>> (4*s))) k = _
    rw [gather_true _ _ hs,CAP.slot_packSum 96 4 _ (fun i _ => bound _ i) k hk,vals k 0 hk,show k+4=j.val by omega]

#print axioms read
end
end T20.FaceTile.Gather
