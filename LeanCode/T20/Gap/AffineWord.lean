import T20.GapOrdinary.Chunks
namespace T20.Separation.Poly
open CAP
noncomputable section

def atZ (g : Fin 3 → ℕ) (z : ℕ) := fun i => if (2:Fin 3)=i then z else g i

theorem absentZ (g : Fin 3 → ℕ) (e : Expr) (h : e.deg 2 = 0) (z : ℕ) :
    signedAt (atZ g z) e = signedAt g e := by
  induction e with
  | lit => rfl
  | var i =>
    have ne : (2:Fin 3) ≠ i := by intro eq; simp [Expr.deg,eq] at h
    simp only [signedAt,atZ,if_neg ne]
  | neg u ih => rw [signedAt,signedAt,ih h]
  | plus a b ha hb =>
    simp only [Expr.deg] at h
    rw [signedAt,signedAt,ha (by omega),hb (by omega)]
  | times a b ha hb =>
    simp only [Expr.deg] at h
    rw [signedAt,signedAt,ha (by omega),hb (by omega)]

theorem linearZ (g : Fin 3 → ℕ) (e : Expr) (h : e.deg 2 ≤ 1) :
    signedAt g e = signedAt (atZ g 0) e +
      (signedAt (atZ g 1) e-signedAt (atZ g 0) e)*(g 2:ℤ) := by
  induction e with
  | lit => simp [signedAt]
  | var i =>
    by_cases eq : (2:Fin 3)=i
    · subst i; simp [signedAt,atZ]
    · simp [signedAt,atZ,eq]
  | neg u ih =>
    simp only [signedAt]
    rw [ih h]
    ring
  | plus a b ha hb =>
    simp only [Expr.deg] at h
    simp only [signedAt]
    rw [ha (by omega),hb (by omega)]
    ring
  | times a b ha hb =>
    simp only [Expr.deg] at h
    simp only [signedAt]
    rcases (show a.deg 2=0 ∨ b.deg 2=0 by omega) with aa|bb
    · rw [absentZ g a aa,absentZ g a aa,hb (by omega)]
      ring
    · rw [absentZ g b bb,absentZ g b bb,ha (by omega)]
      ring

def linearMul (W q : ℕ) (e : Expr) (x : ℤ) :=
  let c := signedAt (atZ (kpt W q) 0) e
  let b := signedAt (atZ (kpt W q) 1) e - c
  c*x + ((b*x) <<< (W*(q*q)))

theorem linearMul_eq (W q : ℕ) (e : Expr) (x : ℤ) (h : e.deg 2 ≤ 1) :
    linearMul W q e x = signedAt (kpt W q) e * x := by
  rw [linearZ (kpt W q) e h]
  simp only [linearMul]
  rw [Int.shiftLeft_eq,show kpt W q 2=2^(W*(q*q)) from rfl,Nat.cast_pow,Nat.cast_ofNat]
  ring

#print axioms linearMul_eq
end
end T20.Separation.Poly
