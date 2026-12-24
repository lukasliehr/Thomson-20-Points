import T20.PairLinear
namespace T20.Pair
open Finset
def columnOK (n col : Nat) : Bool := col < 2^(80*n) && (col &&& ((2^80-2^30)*ones n) == 0)

theorem columnDigits {n col} (ok : columnOK n col = true) :
    col < 2^(80*n) ∧ ∀ j < n, CAP.slot 80 col j < 2^30 := by
  have h : col < 2^(80*n) ∧ (col &&& ((2^80-2^30)*ones n)) = 0 := by simpa [columnOK] using ok
  refine ⟨h.1, CAP.slots_lt_of_and_hi 80 30 n (CAP.slot 80 col) (by decide) (fun j _ => CAP.slot_lt _ _ _) ?_⟩
  rw [CAP.packSum_slot 80 n col h.1, ← oneVector]; exact h.2

set_option maxHeartbeats 2000000 in
theorem rowMagnitude {n j : Nat} (hj : j<n) (c : Fin 7 → ℕ) (g : Fin 7 → ℤ) (corr : ℤ)
    (cols : ∀ l, columnOK n (c l) = true) (hmag : ∑ l, |g l| ≤ (2^34:ℤ)) (hnegs : |corr| ≤ 2^34) :
    |linearValue c g corr j| ≤ 2^66 := by
  let v := fun l => (CAP.slot 80 (c l) j : ℤ)-(bias:ℤ)
  have hv (l) : |v l| ≤ 2^29 := by
    have hn := (columnDigits (cols l)).2 j hj
    apply abs_le.mpr
    dsimp [v,bias]
    norm_num at hn ⊢
    omega
  have ident : linearValue c g corr j = (∑ l, g l*v l)+corr := by
    simp only [linearValue,v,mul_sub,sum_sub_distrib,← sum_mul]; ring
  rw [ident]
  calc
    _ ≤ |∑ l, g l*v l| + |corr| := abs_add_le ..
    _ ≤ (∑ l, |g l*v l|) + |corr| := add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
    _ ≤ (∑ l, |g l| * (2^29:ℤ)) + |corr| := add_le_add (sum_le_sum fun l _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv l) (abs_nonneg _)) le_rfl
    _ ≤ 2^34*2^29+2^34 := by rw [← sum_mul]; exact add_le_add (mul_le_mul_of_nonneg_right hmag (by positivity)) hnegs
    _ ≤ _ := by norm_num
end T20.Pair
