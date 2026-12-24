import T20.PairLanes
namespace T20.FaceProjection
open Finset
def row {m : Nat} (c : Fin m → Nat) (w : Fin m → Int) (j : Nat) : Int :=
  ∑ k, w k*((CAP.slot 80 (c k) j:ℤ)-2^31)
def packed {m : Nat} (n : Nat) (c : Fin m → Nat) (w : Fin m → Int) : Int :=
  (∑ k, w k*(c k:ℤ)) + ((2:ℤ)^70 - 2^31*∑ k, w k)*(Pair.ones n:ℤ)
def val (out j : Nat) := (CAP.slot 80 out j:ℤ)-2^70
theorem proj {m n : Nat} (c : Fin m → Nat) (w : Fin m → Int) (out : Nat)
    (width : ∀ k, c k < 2^(80*n)) (mag : ∀ j<n, |row c w j| ≤ 2^69)
    (agree : packed n c w = (out:ℤ)) (j : Nat) (hj : j<n) : val out j = row c w j := by
  let digit (i : Nat) := (row c w i+2^70).toNat
  have pos (i : Nat) (hi : i<n) : 0 ≤ row c w i + 2^70 := by have h := (abs_le.mp (mag i hi)).1; omega
  have small (i : Nat) (hi : i<n) : digit i < 2^80 := by have h := (abs_le.mp (mag i hi)).2; dsimp [digit]; omega
  have expand (u : Nat) (h : u < 2^(80*n)) : (u:ℤ) = ∑ i ∈ range n,(CAP.slot 80 u i:ℤ)*(2:ℤ)^(80*i) := by
    simpa [CAP.packSum] using congrArg (fun t : Nat => (t:Int)) (CAP.packSum_slot 80 n u h).symm
  have one : (Pair.ones n:ℤ) = ∑ i ∈ range n,(2:ℤ)^(80*i) := by simp [Pair.oneVector,CAP.packSum]
  have coeff (k : Fin m) : w k*(c k:ℤ) = ∑ i ∈ range n,w k*(CAP.slot 80 (c k) i:ℤ)*(2:ℤ)^(80*i) := by
    rw [expand _ (width k),mul_sum]; exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have eq : CAP.packSum 80 n digit = out := by
    apply Int.ofNat_inj.mp
    rw [← agree,packed,sum_congr rfl (fun k _ => coeff k),sum_comm,one,mul_sum,← sum_add_distrib]
    simp only [CAP.packSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    refine sum_congr rfl fun i hi => ?_
    rw [show (digit i:ℤ) = row c w i+2^70 from Int.toNat_of_nonneg (pos i (mem_range.mp hi)),← sum_mul,← add_mul]
    simp [row,mul_sub,sum_sub_distrib,← sum_mul]; ring
  unfold val
  rw [← eq,CAP.slot_packSum 80 n digit small j hj]
  dsimp [digit]
  have := pos j hj
  omega

theorem magnitude {m : Nat} (c : Fin m → Nat) (w : Fin m → Int) (j : Nat)
    (hc : ∀ k, |(CAP.slot 80 (c k) j:ℤ)-2^31| ≤ 2^31)
    (hw : ∑ k, |w k| ≤ 2^38) : |row c w j| ≤ 2^69 := calc
  _ ≤ ∑ k, |w k * ((CAP.slot 80 (c k) j:ℤ)-2^31)| := abs_sum_le_sum_abs _ _
  _ ≤ ∑ k, |w k| * (2:ℤ)^31 := sum_le_sum fun k _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc k) (abs_nonneg _)
  _ ≤ _ := by rw [← sum_mul]; exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans (by norm_num)
end T20.FaceProjection
