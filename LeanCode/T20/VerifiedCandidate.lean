import T20.VerifiedRoot
namespace T20

/-- The candidate and all its intrinsic claims, without the global competitor inequality. -/
theorem verified_candidate :
    ∃ p, critical p ∧ (∀ q, critical q → q=p) ∧
      (let X := conf p
       let sym := fun R : V ≃ₗᵢ[ℝ] V => Set.range (R ∘ X) = Set.range X
       admissible X ∧ e₀ < energy X ∧ energy X < e₀ + 1 / 10^100 ∧
       Nat.card {R // sym R} = 12 ∧
       ∀ R : V ≃ₗᵢ[ℝ] V, sym R ↔ ∃ (j : Fin 3) (s t : ℝ),
         (s=1 ∨ s= -1) ∧ (t=1 ∨ t= -1) ∧ ∀ v : V, R v = turn j (v 0) (s*v 1) (t*v 2)) := by
  obtain ⟨p,critical,unique,near⟩ := Numeric.verified_critical_root
  have hb : CandidateBox p := ⟨critical.1, critical.2.1, critical.2.2.1⟩
  have hd := Numeric.energy_at_root_box p near hb
  have hg := candidate_symmetry p hb near
  exact ⟨p,critical,unique,conf_admissible p hb,hd.1,hd.2,hg.1,hg.2⟩
#print axioms verified_candidate
end T20
