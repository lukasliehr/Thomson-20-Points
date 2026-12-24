import T20.V16.CountBind
namespace T20.Separation.Poly
open CAP CAP.Bernstein
noncomputable section

/-- The degree and coefficient-size bounds still use the original unsigned
expressions. Only the large packed evaluation cancels signs eagerly. -/
def signedAt (g : Fin 3 → ℕ) : Expr → ℤ
  | .lit k => k
  | .var i => g i
  | .neg u => -signedAt g u
  | .plus u v => signedAt g u + signedAt g v
  | .times u v => signedAt g u * signedAt g v

theorem signedAt_eq (g : Fin 3 → ℕ) (e : Expr) :
    signedAt g e = ((e.unsigned g).1:ℤ) - (e.unsigned g).2 := by
  induction e with
  | lit k => simp [signedAt,Expr.unsigned]
  | var i => simp [signedAt,Expr.unsigned]
  | neg v ih => simp [signedAt,Expr.unsigned,ih]
  | plus v w h k => simp [signedAt,Expr.unsigned,h,k];ring
  | times v w h k => simp [signedAt,Expr.unsigned,h,k];ring

def signedWord (P : Params) (data c : ℕ) (e : Expr) :=
  decide (signedAt (kpt P.V P.n.succ) e = (c:ℤ)*((data:ℤ) - (bias P:ℤ)))

theorem word_of_signed {P : Params} {data c : ℕ} {e : Expr} (h : signedWord P data c e = true) :
    wordOK P data c e = true := by
  unfold signedWord at h
  have eq := of_decide_eq_true h
  rw [signedAt_eq] at eq
  let q := e.unsigned (kpt P.V P.n.succ)
  have v : (q.1:ℤ)+(c:ℤ)*(bias P:ℤ)=q.2+(c:ℤ)*data := by
    dsimp [q]
    linarith only [eq]
  have eq' : q.1+c*bias P=q.2+c*data := by exact_mod_cast v
  change Nat.beq (q.1+c*bias P) (q.2+c*data)=true
  rw [eq',Nat.beq_refl]

def signedCheck (P : Params) (data c : ℕ) (e : Expr) :=
  Nat.ble 1 P.V && dataOk P data && degOK P.n.succ e && bitsOK P c e && signedWord P data c e
theorem signed_sound {P data c e} (h : signedCheck P data c e=true) : check P data c e=true := by
  have t := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨t.1,word_of_signed t.2⟩
end
end T20.Separation.Poly

namespace T20.V16.Code
open Rank CAP.Bernstein Separation.Poly
noncomputable section
def signedBind (r : Fraction) (P : Params) (data scale : ℕ) : Bool :=
  let g := Nat.gcd r.den scale
  Nat.ble 1 (scale/g) && signedCheck P data (r.den/g) (.lit (scale/g) * r.num)
theorem signed_bind {r P data scale} (h : signedBind r P data scale=true) : bindOK r P data scale=true := by
  have t := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨t.1,signed_sound t.2⟩
#print axioms signed_bind
end
end T20.V16.Code
