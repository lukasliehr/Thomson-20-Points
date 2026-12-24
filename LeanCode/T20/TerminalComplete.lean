import T20.CompleteAssembly

/-! All terminal checks are closed: the C20 records, the C25 cut faces and the reference
comparisons are joined over their full ranges, so the remaining ranges are empty. -/
namespace T20
noncomputable section

theorem terminal_checks : TerminalChecks where
  reference := by constructor
  chamberCuts := ⟨fun _ a b => absurd (lt_of_le_of_lt a b) (lt_irrefl _)⟩
  rankCells := ⟨fun r h => absurd r.isLt (Nat.not_lt.mpr h)⟩

#print axioms terminal_checks
end
end T20
