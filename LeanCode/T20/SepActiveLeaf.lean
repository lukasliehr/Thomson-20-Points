import T20.SepBernTree
namespace T20.Bern
open CAP CAP.Bernstein
noncomputable section

/-- With zero multiplier, do not even request reduction of the determinant array. -/
def activeLeaf (P : Params) (p q X Y : ℕ) : Bool :=
  if q == 0 then leafOk P p 0 X 0 else leafOk P p q X Y

def activeCut (P : Params) : Cut → ℕ → ℕ → Bool :=
  Cut.rec (motive := fun _ => ℕ → ℕ → Bool)
    (activeLeaf P)
    (fun a _ _ il ir X Y =>
      il (child P a 0 X) (child P a 0 Y) && ir (child P a 1 X) (child P a 1 Y))

theorem active_eq (P : Params) (t : Cut) (X Y : ℕ) :
    activeCut P t X Y = valid P t X Y := by
  induction t generalizing X Y with
  | leaf p q =>
    change activeLeaf P p q X Y = leafOk P p q X Y
    by_cases h : q=0
    · have z : Nat.mul 0 Y = Nat.mul 0 0 := Nat.zero_mul Y
      simp only [activeLeaf,h,beq_self_eq_true,↓reduceIte,leafOk,z]
    · simp [activeLeaf,h]
  | split a l r il ir =>
    change (activeCut P l (child P a 0 X) (child P a 0 Y) && activeCut P r (child P a 1 X) (child P a 1 Y)) = _
    rw [il,ir]
    rfl

theorem active_safe (P : Params) (hp : Pre P) (t : Cut) (X Y : ℕ)
    (ok : activeCut P t X Y=true) : Safe P X Y :=
  valid_safe P hp t X Y ((active_eq P t X Y).symm.trans ok)
theorem active_valid_safe (P : Params) (hp : Pre P) (t : Cut) (X Y : ℕ)
    (ok : activeCut P t X Y=true) : Safe P X Y :=
  active_safe P hp t X Y ok
#print axioms active_valid_safe
end
end T20.Bern
