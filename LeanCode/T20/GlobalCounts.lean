import Mathlib.Tactic
namespace T20.GlobalCounts
/-- Euler's formula and the two face-side counts used in the contact argument. -/
theorem contact_faces {m triangles faces components excess : ℕ}
    (hc : 0 < components) (eu : 20 + faces = m + 2 * components)
    (walks : 2 * m + triangles = 4 * faces + excess)
    (bound : triangles + 72 ≤ 2 * m) :
    components = 1 ∧ excess = 0 ∧ faces - triangles = 54 - m ∧ triangles = 2 * m - 72 := by omega

theorem exceptional_budget {V : ℕ} {slack : ℝ} (hs : 0 ≤ slack)
    (h : slack < (2861204983258 / (2:ℝ)^49) * (5.919 - (V:ℝ))) : V ≤ 5 := by
  have hv : (V:ℝ) < 5.919 := by linarith
  by_contra! hn
  have hn' : 6 ≤ V := by omega
  have h6 : (6:ℝ) ≤ V := by exact_mod_cast hn'
  linarith

theorem hull_histogram {n4 n5 n6 n7 : ℕ} (n : n4+n5+n6+n7 = 20)
    (d : 4*n4+5*n5+6*n6+7*n7 = 108) :
    n6 = 8+n4-2*n7 ∧ n5 = 20-n4-n6-n7 ∧ 6*n4+10*n5+15*n6+21*n7 = 240+n4+n7 := by omega
end T20.GlobalCounts
