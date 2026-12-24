import T20.OctaFinite
import T20.OctaLabelledPairs
import T20.OctaSquareAccounts

namespace T20.Octa
open CaseGeometry TerminalDomain
noncomputable section

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem finite_checks : FiniteChecks where
  diagonals := Canonical.root_checks
  trivariate := Canonical.for_triple
  squares t b hb := Squares.all_blocks ⟨(sourceRole t).1,WsosIndex.banks_valid t⟩ b hb

theorem exclude_48736 {Y : Config} (hy : admissible Y) (h : Hull mask5 Y) :
    150.883431334061779539 ≤ energy Y :=
  exclude_of_finite finite_checks hy h

#print axioms exclude_48736
end
end T20.Octa
