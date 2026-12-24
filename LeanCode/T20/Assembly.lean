import T20.CandidateSymmetry
import T20.Stationary

namespace T20

/-- Root existence, isolation and localization needed to use the enclosed candidate. -/
def CriticalRoot : Prop :=
  ∃ p, critical p ∧ (∀ q, critical q → q = p) ∧
    ∀ i, |p i - Numeric.seed i| ≤ 1 / (10 : ℝ)^104

/-- The stationary low-energy exclusion, including the local equality case.
The quantified competitor has the energy cutoff required by the global reduction. -/
def StationaryRigidity : Prop :=
  ∀ (p : Fin 3 → ℝ), critical p →
    (∀ i, |p i - Numeric.seed i| ≤ 1 / (10 : ℝ)^104) →
    ∀ Y : Config, admissible Y → stationary Y → energy Y ≤ energy (conf p) →
      Congruent Y (conf p)

/-- A global minimizer exists in the admissible space, and every equality competitor
is also a minimizer. This turns the stationary exclusion into the showcase comparison. -/
theorem global_comparison {p : Fin 3 → ℝ} (hc : critical p)
    (hn : ∀ i, |p i - Numeric.seed i| ≤ 1 / (10 : ℝ)^104)
    (rigid : StationaryRigidity) (Y : Config) (hy : admissible Y) :
    energy (conf p) ≤ energy Y ∧ (energy Y = energy (conf p) ↔ Congruent Y (conf p)) := by
  have box : CandidateBox p := ⟨hc.1,hc.2.1,hc.2.2.1⟩
  have ha := conf_admissible p box
  have classify {Z : Config} (hz : minimizes Z) : Congruent Z (conf p) :=
    rigid p hc hn Z hz.1 (stationary_of_minimizes hz) (hz.2 _ ha)
  obtain ⟨M,hM⟩ := exists_minimizer _ ha
  have he := energy_congruent (classify hM)
  have low : ∀ Z, admissible Z → energy (conf p) ≤ energy Z := fun Z hz =>
    he.symm.trans_le (hM.2 Z hz)
  exact ⟨low Y hy, fun eq => classify ⟨hy, fun Z hz => eq.trans_le (low Z hz)⟩,
    fun h => energy_congruent h⟩

/-- Assembly at the literal target, conditional on the two displayed residual results. -/
theorem assemble (remaining : CriticalRoot ∧ StationaryRigidity) : Conclusion := by
  obtain ⟨⟨p,hc,unique,near⟩,rigid⟩ := remaining
  have box : CandidateBox p := ⟨hc.1,hc.2.1,hc.2.2.1⟩
  have digits := Numeric.energy_at_root_box p near box
  have group := candidate_symmetry p box near
  exact ⟨p,hc,unique,conf_admissible p box,digits.1,digits.2,
    global_comparison hc near rigid,group.1,group.2⟩

#print axioms assemble
end T20
