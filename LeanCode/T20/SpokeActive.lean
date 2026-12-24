import T20.SpokeBranch
namespace T20.Bern.Spoke
open CAP CAP.Bernstein T20.Spoke
noncomputable section

def needed (q y : ℕ) : ℕ := if q == 0 then 0 else y
def sparseValid (P : Params) (μ : ℕ) : Branch → ℕ → ℕ → ℕ → Bool :=
  Branch.rec (motive:=fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ Y _ => linearOK P 0 Y 0 0 1 0 0 1)
    (fun p q X Y _ => Nat.ble 1 p && linearOK P X (needed q Y) 0 p q 0 0 0)
    (fun line X Y Z => accepted P X (needed line.q Y) Z μ line)
    (fun a _ _ left right X Y Z =>
      left (child P a 0 X) (child P a 0 Y) (child P a 0 Z) &&
      right (child P a 1 X) (child P a 1 Y) (child P a 1 Z))

theorem sparseValid_eq (P : Params) (μ : ℕ) (tree : Branch) (X Y Z : ℕ) :
    sparseValid P μ tree X Y Z = valid P μ tree X Y Z := by
  induction tree generalizing X Y Z with
  | skip =>
    change linearOK P 0 Y 0 0 1 0 0 1 = linearOK P X Y Z 0 1 0 0 1
    simp only [linearOK,zero_mul]
  | plain p q =>
    change (Nat.ble 1 p && linearOK P X (needed q Y) 0 p q 0 0 0) =
      (Nat.ble 1 p && linearOK P X Y Z p q 0 0 0)
    by_cases h : q=0 <;> simp [linearOK,needed,h]
  | chord l =>
    change accepted P X (needed l.q Y) Z μ l = accepted P X Y Z μ l
    by_cases h : l.q=0
    · simp only [accepted,linearOK,h,mul_zero,zero_mul]
    · simp [needed,h]
  | fork a l r il ir =>
    change (sparseValid P μ l (child P a 0 X) (child P a 0 Y) (child P a 0 Z) &&
      sparseValid P μ r (child P a 1 X) (child P a 1 Y) (child P a 1 Z)) = _
    rw [il,ir]
    rfl

theorem sparse_holds {P : Params} (hp : Pre P) (μ : ℕ) (tree : Branch) (X Y Z : ℕ)
    (ok : sparseValid P μ tree X Y Z=true) : Holds P μ X Y Z :=
  valid_holds hp μ tree X Y Z ((sparseValid_eq P μ tree X Y Z).symm.trans ok)
#print axioms sparse_holds
end
end T20.Bern.Spoke
