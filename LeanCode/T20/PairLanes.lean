import T20.PairKernel
import CAP.Core.PackedLemmas
import Mathlib.Tactic
namespace T20.Pair
open Finset
theorem oneVector (n : Nat) : ones n = CAP.packSum 80 n (fun _ => 1) := by
  change CAP.ones 80 n = _
  exact CAP.ones_eq 80 n (by decide)

theorem laneLimits {v fee : ℤ} (hv : |v| ≤ 2^66) (hf : |fee| ≤ 2^63) :
    0 ≤ v+(pivot:ℤ)-fee ∧ v+(pivot:ℤ)-fee < 2^80 := by
  rcases abs_le.mp hv with ⟨h₁,h₂⟩
  rcases abs_le.mp hf with ⟨h₃,h₄⟩
  norm_num [pivot] at * <;> omega

theorem packedLower {n : Nat} {v : Nat → ℤ} {raw fee : ℤ}
    (positive : ∀ j < n, 0 ≤ v j + (pivot:ℤ) - fee)
    (bounded : ∀ j < n, (v j + (pivot:ℤ) - fee).toNat < 2^80)
    (word : CAP.packSum 80 n (fun j => (v j + (pivot:ℤ) - fee).toNat) = raw.toNat)
    (ok : maskOK n raw = true) : ∀ j < n, fee ≤ v j := by
  have hm : (raw.toNat &&& ((2^80-pivot)*ones n)) = pivot*ones n := by
    simpa only [beq_iff_eq] using (Bool.and_eq_true_iff.mp ok).2
  rw [← word, oneVector] at hm
  have hb := CAP.slots_bounds_of_and_hi 80 73 n pivot (fun j => (v j + (pivot:ℤ)-fee).toNat)
    (by decide) (by decide) bounded hm
  intro j hj
  have low := (hb j hj).1
  have hpos := positive j hj
  omega
end T20.Pair
