import T20.LocalRigidity
import T20.VerifiedCandidate
namespace T20
noncomputable section
/-- Global localization required of the geometric reductions and the remaining
finite certificates: every low-energy stationary configuration admits a
labelling within the verified Gram radius about the supplied reference. -/
def GlobalLocalization : Prop :=
  ∀ Y : Config, admissible Y → stationary Y → energy Y ≤ (150.881568334 : ℝ) →
    ∃ σ : Equiv.Perm (Fin 20), Local.gramDistance (Y ∘ σ) Numeric.referenceConfig ≤ 0.005658

theorem rigidity_of_localization (all_cases : GlobalLocalization) : StationaryRigidity := by
  intro p critical near Y hy stationary cost
  have hb : CandidateBox p := ⟨critical.1,critical.2.1,critical.2.2.1⟩
  have top := (Numeric.energy_at_root_box p near hb).2
  have cutoff : e₀ + 1/10^100 < (150.881568334 : ℝ) := by norm_num [e₀]
  obtain ⟨σ,hσ⟩ := all_cases Y hy stationary (cost.trans (top.trans cutoff).le)
  have relabel : Congruent (Y ∘ σ) Y := ⟨LinearIsometryEquiv.refl ℝ V,σ,fun _ => rfl⟩
  obtain ⟨Q,τ,e⟩ := Local.local_rigidity p critical near (Y ∘ σ) (admissible_congruent relabel hy)
    ((energy_congruent relabel).trans_le cost) hσ
  exact ⟨Q,σ.symm.trans τ,fun i => (congrArg Y (σ.apply_symm_apply i)).symm.trans (e (σ.symm i))⟩

theorem showcase_of_localization (all_cases : GlobalLocalization) : Conclusion :=
  assemble ⟨Numeric.verified_critical_root,rigidity_of_localization all_cases⟩
#print axioms showcase_of_localization
end
end T20
