import T20.RefPrice.Direct
namespace T20.ReferenceStage.Price
open TerminalDomain Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Chamber.Price.Tri
open T20.Crossing (R)

def expedited (W : Certificate) (D : Matrices) (B : Bank) (E : T → R)
    (s : T) (b : Packet) (n bits : ℕ) :=
  aligned s (W.line s) && allowed s b.blocks &&
    Direct.single n bits (residual W D B E s b).num

theorem faster {W D B E s b n bits} (h : expedited W D B E s b n bits=true) :
    quick W D B E s b n bits=true := by
  have a := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨a.1,Direct.one a.2⟩

def sprint (B : Bank) (D : Matrices) (W : Certificate) (q : Task) (p : PairId) (n width : ℕ) :=
  Direct.single n width (shortEquation B D W q p).num
theorem sprint_ok {B D W q p n width} (h : sprint B D W q p n width=true) :
    shortTest B D W q p n width=true := Direct.one h

#print axioms faster
#print axioms sprint_ok
end
end T20.ReferenceStage.Price
