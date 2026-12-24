import T20.RefPrice.Fast
namespace T20.ReferenceStage.Price.Direct
open T20.Separation.Poly CAP CAP.Bernstein
noncomputable section

/-- Direct structural recursors for the same integer evaluations. -/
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

def zero (n w : Nat) (e : Expr) :=
  Nat.ble 1 w && dataOk (T20.Chamber.Price.Tri.cube n w) 0 && Nat.blt (degree 0 e) n.succ && Nat.blt (degree 1 e) n.succ &&
    Nat.blt (degree 2 e) n.succ && Nat.blt (mass e) (1 <<< w) &&
    decide (signed (kpt w n.succ) e = 0)

theorem same (n w : Nat) (e : Expr) :
    zero n w e = signedCheck (T20.Chamber.Price.Tri.cube n w) 0 0 e := by
  simp [zero,degree_eq,mass_eq,signed_eq,signedCheck,degOK,bitsOK,signedWord,
    T20.Chamber.Price.Tri.cube,dataOk,Bool.and_assoc]

#print axioms same
end
end T20.ReferenceStage.Price.Direct
namespace T20.ReferenceStage.Price.Direct
open T20.Separation.Poly CAP CAP.Bernstein
noncomputable section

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

def single (n w : Nat) (e : Expr) :=
  Nat.ble 1 w && dataOk (T20.Chamber.Price.Tri.cube n w) 0 &&
    Nat.blt (total e) n.succ && Nat.blt (mass e) (1 <<< w) &&
    decide (signed (kpt w n.succ) e = 0)

theorem one {n w : Nat} {e : Expr} (h : single n w e=true) :
    signedCheck (T20.Chamber.Price.Tri.cube n w) 0 0 e = true := by
  rw [←same]
  simp only [single,Bool.and_eq_true,Nat.blt_eq] at h
  simp only [zero,Bool.and_eq_true,Nat.blt_eq]
  obtain ⟨⟨⟨t,k⟩,b⟩,eq⟩ := h
  exact ⟨⟨⟨⟨⟨t,lt_of_le_of_lt (bounded 0 e) k⟩,lt_of_le_of_lt (bounded 1 e) k⟩,
    lt_of_le_of_lt (bounded 2 e) k⟩,b⟩,eq⟩

#print axioms one
end
end T20.ReferenceStage.Price.Direct
