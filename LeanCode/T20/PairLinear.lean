import T20.PairLanes
namespace T20.Pair
open Finset

def linearValue (c : Fin 7 → ℕ) (g : Fin 7 → ℤ) (corr : ℤ) (j : ℕ) : ℤ :=
  (∑ l, g l * (CAP.slot 80 (c l) j : ℤ)) + corr - (bias:ℤ)*(∑ l, g l)

def encoded (n : ℕ) (c : Fin 7 → ℕ) (g : Fin 7 → ℤ) (corr fee : ℤ) : ℤ :=
  (∑ l, g l * (c l : ℤ)) + ((pivot:ℤ)-fee+corr-(bias:ℤ)*(∑ l, g l))*(ones n:ℤ)

private theorem colAsSum (n u : ℕ) (hu : u < 2^(80*n)) :
    (u:ℤ) = ∑ j ∈ range n, (CAP.slot 80 u j : ℤ)*(2:ℤ)^(80*j) := by
  simpa [CAP.packSum] using congrArg (fun t : ℕ => (t:ℤ)) (CAP.packSum_slot 80 n u hu).symm

private theorem onesAsSum (n : ℕ) : (ones n:ℤ) = ∑ j ∈ range n, (2:ℤ)^(80*j) := by
  simpa [CAP.packSum] using congrArg (fun t : ℕ => (t:ℤ)) (oneVector n)

theorem encoded_eq (n : ℕ) (c : Fin 7 → ℕ) (g : Fin 7 → ℤ) (corr fee : ℤ)
    (hc : ∀ l, c l < 2^(80*n)) : encoded n c g corr fee =
    ∑ j ∈ range n, (linearValue c g corr j + (pivot:ℤ) - fee)*(2:ℤ)^(80*j) := by
  have each (l : Fin 7) : g l*(c l:ℤ) = ∑ j ∈ range n, (g l*(CAP.slot 80 (c l) j:ℤ))*(2:ℤ)^(80*j) := by
    rw [colAsSum n (c l) (hc l), mul_sum]
    exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  unfold encoded
  rw [sum_congr rfl (fun l _ => each l), sum_comm, onesAsSum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul]
  unfold linearValue
  ring

theorem linearLower (n : ℕ) (c : Fin 7 → ℕ) (g : Fin 7 → ℤ) (corr fee : ℤ)
    (hc : ∀ l, c l < 2^(80*n)) (hv : ∀ j < n, |linearValue c g corr j| ≤ 2^66)
    (hf : |fee| ≤ 2^63) (ok : maskOK n (encoded n c g corr fee) = true) :
    ∀ j < n, fee ≤ linearValue c g corr j := by
  let v := linearValue c g corr
  have h := fun j hj => laneLimits (hv j hj) hf
  apply packedLower (v:=v) (raw:=encoded n c g corr fee) (fee:=fee) (n:=n) (fun j hj => (h j hj).1) _ _ ok
  · intro j hj
    have hh := h j hj
    dsimp [v]
    omega
  · have he : (CAP.packSum 80 n (fun j => (v j + (pivot:ℤ) - fee).toNat) : ℤ) = encoded n c g corr fee := by
      rw [encoded_eq _ _ _ _ _ hc]
      simp only [CAP.packSum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact sum_congr rfl fun j hj => congrArg (· * (2:ℤ)^(80*j)) (Int.toNat_of_nonneg (h j (mem_range.mp hj)).1)
    omega
end T20.Pair
