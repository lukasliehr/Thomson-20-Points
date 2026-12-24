import Mathlib.Tactic
namespace T20.PairFloor
open Finset
theorem signedLower (g q : ℤ) (v : ℝ) (lo : (q:ℝ) ≤ v) (hi : v ≤ (q:ℝ)+1) :
    (g:ℝ)*(q:ℝ) + (min 0 g : ℤ) ≤ (g:ℝ)*v := by
  rcases le_total 0 g with hg | hg
  · rw [min_eq_left hg]; simpa using mul_le_mul_of_nonneg_left lo (show (0:ℝ) ≤ g by exact_mod_cast hg)
  · rw [min_eq_right hg]; have h := mul_le_mul_of_nonpos_left hi (show (g:ℝ) ≤ 0 by exact_mod_cast hg)
    linarith

theorem rowLower (g : Fin 6 → ℤ) (q : Fin 7 → ℤ) (v : Fin 7 → ℝ)
    (lo : ∀ j, (q j:ℝ) ≤ v j) (hi : ∀ j, v j ≤ (q j:ℝ)+1) :
    (2^30:ℝ)*(q 0:ℝ) + ∑ l, ((g l:ℝ)*(q l.succ:ℝ) + (min 0 (g l) : ℤ)) ≤
    (2^30:ℝ)*v 0 + ∑ l, (g l:ℝ)*v l.succ :=
  add_le_add (mul_le_mul_of_nonneg_left (lo 0) (by positivity))
    (sum_le_sum fun l _ => signedLower (g l) (q l.succ) _ (lo _) (hi _))

theorem cellLower {n : ℕ} (w v : Fin n → ℝ) (b : ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (h : ∀ i, b ≤ v i) : b ≤ ∑ i, w i * v i := by
  calc
    b = ∑ i, w i * b := by rw [← sum_mul,h1,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
end T20.PairFloor
