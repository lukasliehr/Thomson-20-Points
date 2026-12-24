import T20.Gap.Fast
namespace T20.Separation.Poly
open CAP
noncomputable section

theorem overwrite (g : Fin 3 → ℕ) (x y : ℕ) : atZ (atZ g x) y = atZ g y := by
  funext i
  by_cases eq : (2:Fin 3)=i <;> simp [atZ,eq]

theorem atTwo (g : Fin 3 → ℕ) (e : Expr) (low : e.deg 2 ≤ 1) :
    signedAt (atZ g 2) e = 2*signedAt (atZ g 1) e - signedAt (atZ g 0) e := by
  rw [linearZ (atZ g 2) e low,overwrite,overwrite,show atZ g 2 2 = 2 from rfl]
  push_cast
  ring

theorem secondZ (g : Fin 3 → ℕ) (e : Expr) (h : e.deg 2 ≤ 2) :
    2*signedAt g e = 2*signedAt (atZ g 0) e +
      (4*signedAt (atZ g 1) e-3*signedAt (atZ g 0) e-signedAt (atZ g 2) e)*(g 2:ℤ) +
      (signedAt (atZ g 2) e-2*signedAt (atZ g 1) e+signedAt (atZ g 0) e)*(g 2:ℤ)^2 := by
  induction e with
  | lit n => simp only [signedAt]; ring
  | var i =>
    by_cases hi : (2:Fin 3)=i
    · subst i; simp [signedAt,atZ]
    · simp [signedAt,atZ,hi]; ring
  | neg u ih =>
    simp only [signedAt]
    linarith only [ih h]
  | plus u v hu hv =>
    simp only [Expr.deg] at h
    simp only [signedAt]
    linarith only [hu (by omega),hv (by omega)]
  | times a b ha hb =>
    simp only [Expr.deg] at h
    simp only [signedAt]
    by_cases da : a.deg 2=0
    · simp only [absentZ g a da]
      linarith only [congrArg (signedAt g a * ·) (hb (by omega))]
    by_cases db : b.deg 2=0
    · simp only [absentZ g b db]
      linarith only [congrArg (· * signedAt g b) (ha (by omega))]
    have lo : a.deg 2 ≤ 1 := by omega
    have hi : b.deg 2 ≤ 1 := by omega
    rw [linearZ g a lo,linearZ g b hi,atTwo g a lo,atTwo g b hi]
    ring

def quadMul (W q : ℕ) (e : Expr) (x : ℤ) :=
  let f := signedAt (atZ (kpt W q) 0) e
  let g := signedAt (atZ (kpt W q) 1) e
  let h := signedAt (atZ (kpt W q) 2) e
  let s := W*(q*q)
  (2*f*x + (((4*g-3*f-h)*x) <<< s) + (((h-2*g+f)*x) <<< (2*s))) / 2

theorem quadMul_eq (W q : ℕ) (e : Expr) (x : ℤ) (h : e.deg 2 ≤ 2) :
    quadMul W q e x = signedAt (kpt W q) e * x := by
  have eq := congrArg (· * x) (secondZ (kpt W q) e h)
  rw [show kpt W q 2=2^(W*(q*q)) from rfl,Nat.cast_pow,Nat.cast_ofNat] at eq
  simp only [quadMul,Int.shiftLeft_eq,mul_comm 2 (W*(q*q)),pow_mul]
  simp only [pow_mul] at eq
  apply Int.ediv_eq_of_eq_mul_right (by decide : (2:ℤ) ≠ 0)
  linarith only [eq]

#print axioms quadMul_eq
end
end T20.Separation.Poly
