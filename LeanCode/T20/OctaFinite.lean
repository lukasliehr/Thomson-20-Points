import T20.OctaCanonicalAccounting
import T20.OctaPairAccounts

namespace T20.Octa
open CaseGeometry TerminalDomain
noncomputable section
/-- Only finite checks remain in the 48736 exclusion. All bounds are interpreted
on the real, labelled hull by the theorems below. -/
structure FiniteChecks : Prop where
  diagonals : ∀ p : Fin 190, Accounting.DiagonalsOK (Order.pair p).1 (Order.pair p).2 ∧
    Accounting.DiagonalsOK (Order.pair p).2 (Order.pair p).1
  trivariate : ∀ t : Fin 1140, Shapes.labelOK t ∧ Shapes.wiring t ∧ Canonical.check (Shapes.shape t)=true
  squares : ∀ t : Fin 1140, Canonical.BlockIdentities t

theorem balance_of_finite (c : FiniteChecks) {Y : Config} (hy : admissible Y) : Balance Y := by
  apply Accounting.balance_of_local_identities Y (Accounting.diagonal_identity hy)
  · intro p
    have h : (Order.pair p).1 < (Order.pair p).2 := (Accounting.pairEquiv p).property
    apply Accounting.physical_pair hy p _ _ h
    · exact PairExpansion.receipts _ _ h
    · exact c.diagonals p
  · intro t
    obtain ⟨ht,hw,hc⟩ := c.trivariate t
    exact Canonical.labelled_identity ht hw hc (c.squares t) Y

theorem exclude_of_finite (c : FiniteChecks) {Y : Config} (hy : admissible Y) (h : Hull mask5 Y) :
    150.883431334061779539 ≤ energy Y :=
  energy_lower hy h (factors_of_balance hy h (balance_of_finite c hy))

#print axioms exclude_of_finite
end
end T20.Octa
