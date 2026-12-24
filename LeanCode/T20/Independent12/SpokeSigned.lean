import T20.SpokeRender
import T20.V16.Signed

namespace T20.Spoke.Render
open Valence _root_.T20.Inner Rank Rank.Fraction Curves Finset Separation CAP.Bernstein
noncomputable section

/-- Use the existing signed packed evaluator for the wide identity. -/
def signedCheck (D : T20.Spoke.Data) (a b c : Cl) (s t r : Bern.Span) (off : ℤ)
    (den W : ℕ) (P : Params) (p scale : ℕ) : Bool :=
  Valence.Compact.front W P p &&
    V16.Code.signedBind (expr D a b c s t r off den) (Wide.wide W P) (Wide.table W P p) scale

theorem check_of_signed {D : T20.Spoke.Data} {a b c : Cl} {s t r : Bern.Span}
    {off : ℤ} {den W : ℕ} {P : Params} {p scale : ℕ}
    (h : signedCheck D a b c s t r off den W P p scale = true) :
    check D a b c s t r off den W P p scale = true :=
  let ok := Bool.and_eq_true_iff.mp h
  Bool.and_eq_true_iff.mpr ⟨ok.1, V16.Code.signed_bind ok.2⟩

#print axioms check_of_signed
end
end T20.Spoke.Render
