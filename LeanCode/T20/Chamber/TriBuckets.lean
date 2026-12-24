import T20.Chamber.TriProof
namespace T20.Chamber.Price.Tri
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open Finset CaseGeometry TerminalChebyshev Separation.Poly
noncomputable section

/-- Build the universal theorem from 30 small groups. Each group has 38 labels. -/
def bucket (a : Fin 30) (b : Fin 38) : T :=
  ⟨a.val * 38 + b.val,by omega⟩

theorem every {P : T → Prop} (q : ∀ a b, P (bucket a b)) : ∀ t, P t := by
  intro t
  let a : Fin 30 := ⟨t.val/38,by omega⟩
  let b : Fin 38 := ⟨t.val%38,by omega⟩
  have h : bucket a b = t := by
    ext
    simp only [bucket,a,b]
    omega
  rw [←h]
  exact q _ _

#print axioms every
end
end T20.Chamber.Price.Tri
