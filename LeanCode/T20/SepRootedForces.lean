import T20.SepBands
import T20.TerminalRooted
import T20.SepHarmonicBase

open scoped RealInnerProductSpace
open Finset Submodule
noncomputable section
namespace T20.Separation

/-- Real part of the product of the two tangential complex coordinates,
raised to the angular order, at an arbitrary unit root. -/
abbrev tangentPower := TerminalRooted.circle

theorem tangent_positive (n : V) (hn : ‖n‖=1) {Y : Config} (ha : admissible Y) (k : ℕ) :
    PosKernel (fun i j => tangentPower ⟪n,Y i⟫ ⟪n,Y j⟫ ⟪Y i,Y j⟫ k) :=
  fun a => TerminalRooted.physical_column univ n hn Y ha.2 a k

theorem weighted_forces {Y : Config} (hy : admissible Y) (hs : stationary Y)
    (weight : Label → Label → ℝ) :
    (∑ i,∑ j, 2*(∑ k ∈ others i j,weight i j*forceProj Y i j k)) =
      -(∑ i,∑ j, weight i j*(1+gram Y i j)*‖Y i-Y j‖⁻¹) := by
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j
    simp [forceProj,gram_one hy]
  · rw [← mul_sum,sum_anchors h,proj_sum hs,proj_self]
    linear_combination -(weight i j)*proj_anchor hy h

#print axioms tangent_positive
#print axioms weighted_forces
end T20.Separation
