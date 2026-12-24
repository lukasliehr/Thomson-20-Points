import CAP.Wsos.Cheb
import Mathlib.Tactic
noncomputable section
namespace T20.GeometryChebOuter
open CAP.Wsos

theorem inc (x : ℝ) (hx : 1≤x) (m : ℕ) :
    1≤tV x m ∧ 0≤tV x (m+1)-tV x m := by
  induction m with
  | zero => simp [tV]; linarith
  | succ m ih =>
    have h0 : 1≤tV x (m+1) := by linarith [ih.1,ih.2]
    refine ⟨h0,?_⟩
    rw [show tV x (m+1+1) = 2*x*tV x (m+1)-tV x m from rfl]
    linarith only [ih.2,mul_nonneg (sub_nonneg.mpr hx) (show 0≤tV x (m+1) by linarith)]

theorem monotone (m : ℕ) {x y : ℝ} (hx : 1≤x) (hy : x≤y) :
    tV x m≤tV y m ∧ tV x (m+1)-tV x m≤tV y (m+1)-tV y m := by
  induction m with
  | zero => simp [tV]; linarith
  | succ m ih =>
    have h0 : tV x (m+1)≤tV y (m+1) := by linarith only [ih.1,ih.2]
    refine ⟨h0,?_⟩
    rw [show tV x (m+1+1) = 2*x*tV x (m+1)-tV x m from rfl,
      show tV y (m+1+1) = 2*y*tV y (m+1)-tV y m from rfl]
    linarith only [ih.2,mul_le_mul (show x-1≤y-1 by linarith) h0
      (show 0≤tV x (m+1) by linarith [(inc x hx (m+1)).1]) (show 0≤y-1 by linarith)]
theorem extended (m : ℕ) {x t : ℝ} (ht : 1≤t) (hx : x∈Set.Icc (-1:ℝ) t) :
    |tV x m| ≤ tV t m := by
  by_cases e : x≤1
  · exact (abs_tV_le (abs_le.mpr ⟨hx.1,e⟩) m).trans (inc t ht m).1
  · rw [abs_of_nonneg (by linarith only [(inc x (le_of_not_ge e) m).1] : 0≤tV x m)]
    exact (monotone m (le_of_not_ge e) hx.2).1
end T20.GeometryChebOuter
