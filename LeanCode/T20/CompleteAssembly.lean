import T20.ReducedAssembly

/-! The global argument of `showcase_of_remaining_checks` with the C18 exclusion passed as
the finished archive theorem, instead of page by page. -/
namespace T20
open CaseGeometry TerminalDomain
noncomputable section

theorem conclusion_of (terminal : TerminalChecks)
    (c18 : ∀ r : T20.CensusPosition,r.route=1 → r.mask≠FaceLeaf0.mask → ∀ Y : Config,admissible Y →
      stationary Y → CaseGeometry.Hull r.mask Y → lowEnergy Y → False) : Conclusion := by
  apply showcase_of_outstanding
  refine ⟨?_,?_,terminal.toRemainder⟩
  · intro Y ha hs hu
    have checked := FiniteLedger.complete
    have shell := Dummy.shell_of_sign Bern.PoleStrongT3.Fresh.certified
    obtain ⟨A⟩ := build_atlas verified_ranges checked.contacts Y ha hs hu (shell.support ha hs hu)
    exact A.minimum_cover shell checked.contacts checked.degree
      Spoke.EightAssembly.fastComparison preferred_census ha hs hu
  · intro r route Y ha hs geometry hu
    by_cases first : r.mask=FaceLeaf0.mask
    · rw [first] at geometry
      have excl := FaceLeaf0.excluded Y ha geometry
      exact (not_lt_of_ge hu) (by norm_num at excl ⊢; exact excl)
    exact c18 r route first Y ha hs geometry hu

#print axioms conclusion_of
end
end T20
