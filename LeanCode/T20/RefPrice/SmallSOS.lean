import T20.RefPrice.Squares
namespace T20.ReferenceStage.Price.SquareCheck
open T20.Separation.Poly CAP CAP.Bernstein
noncomputable section

def mass : Expr → ℕ :=
  Expr.rec (motive:=fun _ => ℕ) (fun k => k) (fun _ => 1) (fun _ v => v)
    (fun _ _ => Nat.add) (fun _ _ => Nat.mul)

def degree (i : Fin 3) : Expr → ℕ :=
  Expr.rec (motive:=fun _ => ℕ) (fun _ => 0) (fun j => if i=j then 1 else 0)
    (fun _ v => v) (fun _ _ => max) (fun _ _ => Nat.add)

def signed (g : Fin 3 → ℕ) : Expr → ℤ :=
  Expr.rec (motive:=fun _ => ℤ) (fun k => k) (fun i => g i)
    (fun _ v => -v) (fun _ _ a b => a+b) (fun _ _ a b => a*b)

theorem mass_eq (e : Expr) : mass e = magnitude e := by
  induction e with
  | lit k => simp [mass,magnitude,Expr.unsigned]
  | var i => simp [mass,magnitude,Expr.unsigned]
  | neg v h =>
    change mass v = _
    rw [h]
    simp [magnitude,Expr.unsigned,Nat.add_comm]
  | plus v w a b =>
    change mass v + mass w = _
    rw [a,b]
    simp only [magnitude,Expr.unsigned,Prod.fst_add,Prod.snd_add,show ∀ x y : ℕ, x.add y = x+y from fun _ _ => rfl]
    ring
  | times v w a b =>
    change mass v * mass w = _
    rw [a,b]
    simp only [magnitude,Expr.unsigned,show ∀ x y : ℕ, x.add y = x+y from fun _ _ => rfl]
    ring

theorem degree_eq (i : Fin 3) (e : Expr) : degree i e = Expr.deg i e := by
  induction e with
  | lit k => rfl
  | var j => rfl
  | neg v h => exact h
  | plus v w a b => exact congrArg₂ max a b
  | times v w a b => exact congrArg₂ Nat.add a b

theorem signed_eq (g : Fin 3 → ℕ) (e : Expr) : signed g e = signedAt g e := by
  induction e with
  | lit k => rfl
  | var j => rfl
  | neg v h => exact congrArg Neg.neg h
  | plus v w a b => exact congrArg₂ (·+·) a b
  | times v w a b => exact congrArg₂ (·*·) a b

def total : Expr → ℕ :=
  Expr.rec (motive:=fun _ => ℕ) (fun _ => 0) (fun _ => 1)
    (fun _ v => v) (fun _ _ => max) (fun _ _ => Nat.add)

theorem bounded (i : Fin 3) (e : Expr) : degree i e ≤ total e := by
  induction e with
  | lit k => exact Nat.le_refl _
  | var j =>
    change (if i=j then 1 else 0) ≤ (1:Nat)
    split <;> decide
  | neg v h => exact h
  | plus v w a b => exact max_le_max a b
  | times v w a b => exact Nat.add_le_add a b

def verify (P : Params) (data c : ℕ) (e : Expr) :=
  Nat.ble 1 P.V && dataOk P data &&
    (Nat.blt (total e) P.n.succ ||
      (Nat.blt (degree 0 e) P.n.succ && Nat.blt (degree 1 e) P.n.succ &&
      Nat.blt (degree 2 e) P.n.succ)) &&
    Nat.blt (Nat.add (mass e) (Nat.mul c (Nat.shiftLeft 1 P.aH))) (Nat.shiftLeft 1 P.V) &&
    decide (signed (kpt P.V P.n.succ) e = (c:ℤ)*((data:ℤ) - (bias P:ℤ)))

theorem checked {P data c e} (h : verify P data c e = true) :
    signedCheck P data c e = true := by
  simp only [verify,Bool.and_eq_true,Bool.or_eq_true_iff,Nat.blt_eq,mass_eq,signed_eq] at h
  simp only [signedCheck,degOK,bitsOK,signedWord,Bool.and_eq_true,Nat.blt_eq,←degree_eq]
  obtain ⟨⟨⟨a,b⟩,m⟩,z⟩ := h
  refine ⟨⟨⟨a,?_⟩,m⟩,z⟩
  rcases b with hit|ok
  · exact ⟨⟨lt_of_le_of_lt (bounded _ _) hit,lt_of_le_of_lt (bounded _ _) hit⟩,
      lt_of_le_of_lt (bounded _ _) hit⟩
  · exact ok

#print axioms checked
end
end T20.ReferenceStage.Price.SquareCheck
