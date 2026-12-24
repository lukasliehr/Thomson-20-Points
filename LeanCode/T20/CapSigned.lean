import T20.GeometryDummyRender
import T20.V16.Signed

namespace T20.Dummy.Render
open T20.Rank Rank.Fraction T20.Valence CAP.Bernstein
noncomputable section

def signedTest (D : Certificate) (a b c : Cl) (W : ℕ) (P : Params) (p scale : ℕ) : Bool :=
  front W P p && V16.Code.signedBind (expr D a b c) (Wide.wide W P) (Wide.table W P p) scale

theorem test_of_signed {D : Certificate} {a b c : Cl} {W : ℕ} {P : Params} {p scale : ℕ}
    (h : signedTest D a b c W P p scale = true) :
    test D a b c W P p scale = true := by
  have ok := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨ok.1,V16.Code.signed_bind ok.2⟩

#print axioms test_of_signed
end
end T20.Dummy.Render
