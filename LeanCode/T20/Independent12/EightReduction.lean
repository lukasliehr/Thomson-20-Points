import T20.Independent12.EightBase
import T20.Independent12.EightCoefficient0

namespace T20.Spoke.EightAssembly
open Bern

/-- All four original polynomial identities hold, including the
separated-box debit. Only its sign proof is needed from the worker. -/
theorem tensors (h : LastGram) :
    Tensors eight 8 0.455 eightCount eightAngle :=
  withLastBox sourceEight0 h

theorem comparison (h : LastGram) : CaseGeometry.ValenceComparisons :=
  Spoke.valence ⟨tensors h, tensorsNine⟩

#print axioms tensors
#print axioms comparison
end T20.Spoke.EightAssembly
