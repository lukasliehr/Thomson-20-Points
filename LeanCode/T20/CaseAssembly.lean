import T20.TerminalRemainder
namespace T20
noncomputable section
structure OutstandingGlobal : Prop where
  cover : ∀ Y : Config, admissible Y → stationary Y → lowEnergy Y →
    ∃ (σ : Equiv.Perm (Fin 20)) (r : CensusPosition), CaseGeometry.Hull r.mask (Y ∘ σ)
  face : ∀ (r : CensusPosition), r.route = 1 → ∀ Z : Config, admissible Z → stationary Z →
    CaseGeometry.Hull r.mask Z → lowEnergy Z → False
  terminal : TerminalRemainder

theorem showcase_of_outstanding (h : OutstandingGlobal) : Conclusion :=
  showcase_of_remaining ⟨h.cover,h.face,h.terminal.reference_case,h.terminal.other_cases⟩
#print axioms showcase_of_outstanding
end
end T20
