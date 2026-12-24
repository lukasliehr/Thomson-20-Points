import T20.Model
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace T20
noncomputable section

def CandidateBox (p : Fin 3 → ℝ) : Prop :=
  p 0 ∈ Set.Icc (693/1000 : ℝ) (694/1000) ∧
  p 1 ∈ Set.Icc (542/1000 : ℝ) (543/1000) ∧
  p 2 ∈ Set.Icc (819/1000 : ℝ) (820/1000)

theorem turn_sq (j : Fin 3) (x y z : ℝ) :
    ‖turn j x y z‖^2 = x^2+y^2+z^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  fin_cases j
  · change (1*x-0*y)^2+(0*x+1*y)^2+z^2 = _
    ring
  · change ((-1/2)*x-(Real.sqrt 3/2)*y)^2+((Real.sqrt 3/2)*x+(-1/2)*y)^2+z^2 = _
    linear_combination (x^2+y^2)/4 * hs
  · change ((-1/2)*x-(-Real.sqrt 3/2)*y)^2+((-Real.sqrt 3/2)*x+(-1/2)*y)^2+z^2 = _
    linear_combination (x^2+y^2)/4 * hs

private theorem radius_sq (z : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) :
    (Real.sqrt (1-z^2))^2 = 1-z^2 := by
  apply Real.sq_sqrt
  nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ 1+z by linarith [hz.1])]

private theorem upper_sq (j : Fin 3) (z : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) :
    ‖turn j (Real.sqrt (1-z^2)/2) (Real.sqrt 3*Real.sqrt (1-z^2)/2) z‖^2 = 1 := by
  rw [turn_sq]
  linear_combination ((Real.sqrt (1-z^2))^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3) + radius_sq z hz

private theorem lower_sq (j : Fin 3) (z : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) :
    ‖turn j (Real.sqrt (1-z^2)) 0 z‖^2 = 1 := by
  rw [turn_sq]
  nlinarith [radius_sq z hz]

private theorem equator_sq (j : Fin 3) (e z : ℝ) (he : e^2=1) (hz : -1 ≤ z ∧ z ≤ 1) :
    ‖turn j z (e*Real.sqrt (1-z^2)) 0‖^2 = 1 := by
  rw [turn_sq, mul_pow, he]
  nlinarith [radius_sq z hz]

set_option maxHeartbeats 1000000 in
theorem conf_norm_range (p : Fin 3 → ℝ) (h : ∀ i, -1 ≤ p i ∧ p i ≤ 1) (i : Fin 20) : ‖conf p i‖ = 1 := by
  have ha := h 0
  have hb := h 1
  have hc := h 2
  have hsq : ‖conf p i‖ ^ 2 = 1 := by
    fin_cases i
    · exact lower_sq 0 (-(p 1)) (by constructor <;> linarith [hb.1,hb.2])
    · exact equator_sq 2 (-1) (p 2) (by norm_num) (by constructor <;> linarith [hc.1,hc.2])
    · exact upper_sq 0 (p 0) (by constructor <;> linarith [ha.1,ha.2])
    · exact lower_sq 2 (p 1) (by constructor <;> linarith [hb.1,hb.2])
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (0:ℝ)^2+0^2+1^2=1
      norm_num
    · exact upper_sq 2 (-(p 0)) (by constructor <;> linarith [ha.1,ha.2])
    · exact equator_sq 0 (-1) (p 2) (by norm_num) (by constructor <;> linarith [hc.1,hc.2])
    · exact upper_sq 2 (p 0) (by constructor <;> linarith [ha.1,ha.2])
    · exact lower_sq 2 (-(p 1)) (by constructor <;> linarith [hb.1,hb.2])
    · exact lower_sq 0 (p 1) (by constructor <;> linarith [hb.1,hb.2])
    · exact upper_sq 1 (p 0) (by constructor <;> linarith [ha.1,ha.2])
    · exact lower_sq 1 (p 1) (by constructor <;> linarith [hb.1,hb.2])
    · exact equator_sq 2 (1) (p 2) (by norm_num) (by constructor <;> linarith [hc.1,hc.2])
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (0:ℝ)^2+0^2+(-1)^2=1
      norm_num
    · exact upper_sq 1 (-(p 0)) (by constructor <;> linarith [ha.1,ha.2])
    · exact equator_sq 0 (1) (p 2) (by norm_num) (by constructor <;> linarith [hc.1,hc.2])
    · exact equator_sq 1 (1) (p 2) (by norm_num) (by constructor <;> linarith [hc.1,hc.2])
    · exact equator_sq 1 (-1) (p 2) (by norm_num) (by constructor <;> linarith [hc.1,hc.2])
    · exact lower_sq 1 (-(p 1)) (by constructor <;> linarith [hb.1,hb.2])
    · exact upper_sq 0 (-(p 0)) (by constructor <;> linarith [ha.1,ha.2])
  nlinarith [norm_nonneg (conf p i)]

theorem conf_norm (p : Fin 3 → ℝ) (h : CandidateBox p) (i : Fin 20) : ‖conf p i‖ = 1 := by
  apply conf_norm_range p _ i
  intro j
  fin_cases j
  · change -1 ≤ p 0 ∧ p 0 ≤ 1
    constructor <;> linarith [h.1.1,h.1.2]
  · change -1 ≤ p 1 ∧ p 1 ≤ 1
    constructor <;> linarith [h.2.1.1,h.2.1.2]
  · change -1 ≤ p 2 ∧ p 2 ≤ 1
    constructor <;> linarith [h.2.2.1,h.2.2.2]
#print axioms conf_norm
end
end T20
