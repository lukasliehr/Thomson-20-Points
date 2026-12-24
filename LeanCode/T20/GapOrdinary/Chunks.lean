import T20.GapOrdinary.Identity

/-! Compositional certificates for a signed Kronecker evaluation. All proposed
integers are checked by equality. Bounds on the whole expression are unchanged. -/
noncomputable section
namespace T20.GapOrdinary.Chunks
open CAP.Bernstein CAP
open T20.Crossing (R)
open T20.CrossStretch T20.Separation.Poly

def point (P : Params) := kpt P.V (Nat.succ P.n)

def child (right : Bool) : Expr → Expr
  | .plus a b | .times a b => if right then b else a
  | .neg a => a
  | e => e

def follow (e : Expr) : List Bool → Expr
  | [] => e
  | b::bs => follow (child b e) bs

def combine (g : Fin 3 → ℕ) (x y : ℤ) : Expr → ℤ
  | .lit k => k
  | .var i => g i
  | .neg _ => -x
  | .plus _ _ => x + y
  | .times _ _ => x * y

theorem join {g : Fin 3 → ℕ} {e : Expr} {x y : ℤ}
    (a : signedAt g (child false e) = x)
    (b : signedAt g (child true e) = y) (z : ℤ)
    (ok : combine g x y e = z) : signedAt g e = z := by
  cases e <;> simp_all only [child, Bool.false_eq_true, if_false, if_true, combine, signedAt]

def Value (P : Params) (a : R) (d : ℕ) (v : ℤ) : Prop :=
  signedAt (point P) a.num * (d:ℤ) = (a.den:ℤ) * v

instance (P a d v) : Decidable (Value P a d v) := by unfold Value; infer_instance

variable {P : Params} {a b : R} {d e : ℕ} {x y : ℤ}

theorem Value.neg (ha : Value P a d x) : Value P (-a) d (-x) := by
  change -signedAt (point P) a.num * (d:ℤ) = (a.den:ℤ) * -x
  rw [neg_mul, mul_neg, show signedAt _ _ * (d:ℤ) = (a.den:ℤ) * x from ha]

theorem Value.mul (ha : Value P a d x) (hb : Value P b e y) :
    Value P (a*b) (d*e) (x*y) := by
  change signedAt (point P) a.num * signedAt (point P) b.num *
    ((d*e:ℕ):ℤ) = ((a.den*b.den:ℕ):ℤ) * (x*y)
  rw [Nat.cast_mul, Nat.cast_mul, mul_mul_mul_comm, show signedAt _ _ * (d:ℤ) =
    (a.den:ℤ)*x from ha, show signedAt _ _ * (e:ℤ) = (b.den:ℤ)*y from hb, mul_mul_mul_comm]

theorem Value.add (ha : Value P a d x) (hb : Value P b d y) :
    Value P (a+b) d (x+y) := by
  change ((stretch a.den b.den:ℤ)*signedAt (point P) a.num +
    (stretch b.den a.den:ℤ)*signedAt (point P) b.num) * (d:ℤ) =
    ((a.den * stretch a.den b.den:ℕ):ℤ) * (x+y)
  rw [add_mul, mul_assoc, mul_assoc, show signedAt _ _ * (d:ℤ) = (a.den:ℤ)*x from ha,
    show signedAt _ _ * (d:ℤ) = (b.den:ℤ)*y from hb, mul_add, Nat.cast_mul]
  rw [← mul_assoc, ← mul_assoc, mul_comm (stretch a.den b.den:ℤ),
    mul_comm (stretch b.den a.den:ℤ),
    show (b.den:ℤ) * stretch b.den a.den = (a.den:ℤ) * stretch a.den b.den by
      exact_mod_cast stretch_eq b.den a.den]

theorem Value.sub (ha : Value P a d x) (hb : Value P b d y) :
    Value P (a-b) d (x-y) := ha.add hb.neg

theorem Value.divide (ha : Value P a d x) {k : ℕ} (hk : 0 < k) :
    Value P (a.divide k) (d*k) x := by
  change signedAt _ a.num * ((d*k:ℕ):ℤ) = ((a.den * max 1 k:ℕ):ℤ) * x
  rw [max_eq_right hk, Nat.cast_mul, Nat.cast_mul, ← mul_assoc,
    show signedAt _ _ * (d:ℤ) = (a.den:ℤ) * x from ha, mul_right_comm]

theorem Value.word {X : ℕ}
    (ha : Value P a d ((X:ℤ) - (bias P:ℤ))) :
    signedWord P X (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true := by
  apply decide_eq_true
  change (stretch a.den d:ℤ) * signedAt (point P) a.num =
    (stretch d a.den:ℤ) * ((X:ℤ) - (bias P:ℤ))
  apply mul_left_cancel₀ (show (a.den:ℤ) ≠ 0 by exact_mod_cast a.pos.ne')
  rw [← mul_assoc, show (a.den:ℤ) * stretch a.den d = (d:ℤ) * stretch d a.den by
    exact_mod_cast stretch_eq a.den d, mul_comm (d:ℤ), mul_assoc,
    mul_comm (d:ℤ), show signedAt _ _ * (d:ℤ) =
      (a.den:ℤ) * ((X:ℤ) - (bias P:ℤ)) from ha, mul_left_comm]

def bounds (a : R) (P : Params) (X d : ℕ) :=
  let target := Expr.lit (stretch a.den d) * a.num
  Nat.ble 1 P.V && dataOk P X && degOK P.n.succ target && bitsOK P (stretch d a.den) target

theorem Value.checked {X : ℕ}
    (ha : Value P a d ((X:ℤ) - (bias P:ℤ))) (h : bounds a P X d = true) :
    signedIdentity a P X d = true :=
  Bool.and_eq_true_iff.mpr ⟨h, ha.word⟩

#print axioms Value.checked
end T20.GapOrdinary.Chunks
