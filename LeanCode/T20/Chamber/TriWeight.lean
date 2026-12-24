import T20.Chamber.TriSquares
namespace T20.Chamber.Price.Tri
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open Finset CaseGeometry TerminalChebyshev Separation.Poly
noncomputable section

def determinant (x y z : R) : R :=
  R.nat 1 + R.nat 2*x*y*z - x^2 - y^2 - z^2

def support (x y z : R) : R :=
  determinant x y z - Circuit.frac (2*(161/200)^2/(1-(161/200)^2)) *
    (R.nat 1-x)*(R.nat 1-y)*(R.nat 1-z)

def weight (W : Certificate) (t : T) (ρ : A → A) (j : ℕ) : R :=
  if j=0 then R.nat 1 else
  if j=1 then determinant (U W t 0) (U W t 1) (U W t 2) else
  if j=2 then support (U W t 0) (U W t 1) (U W t 2) else
  if j<6 then R.nat 1 + X (ρ (Fin.ofNat 3 j))
  else R.nat 1 - X (ρ (Fin.ofNat 3 j))

theorem det_value (W : Certificate) (Y : Config) (t : T) :
    value W Y t (determinant (U W t 0) (U W t 1) (U W t 2)) =
    Bern.det (product Y (u t) (v t)) (product Y (u t) (w t)) (product Y (v t) (w t)) := by
  have a := t0 W Y t
  have b := t1 W Y t
  have c := t2 W Y t
  unfold value at a b c ⊢
  simp only [determinant,Bern.det,R.val_add,R.val_mul,R.val_sub,R.val_pow,R.val_nat,
    Nat.cast_one,Nat.cast_ofNat,a,b,c]

theorem support_value (W : Certificate) (Y : Config) (t : T) :
    value W Y t (support (U W t 0) (U W t 1) (U W t 2)) =
    supportPoly (product Y (v t) (w t)) (product Y (u t) (w t)) (product Y (u t) (v t)) 0.805 := by
  have a := t0 W Y t
  have b := t1 W Y t
  have c := t2 W Y t
  have d := det_value W Y t
  unfold value at a b c d ⊢
  simp only [support,R.val_sub,R.val_mul,Circuit.frac_val,R.val_nat,Nat.cast_one,d,a,b,c]
  norm_num [Bern.det,supportPoly]
  ring

def permitted (r : Chamber.Row) (t : T) (j : ℕ) :=
  j=2 → triangle (matrix r) (u t) (v t) (w t)

theorem safe {W : Certificate} {r : Chamber.Row} {Y : Config} {t : T}
    (rangeOK : W.rangeOK r) (hy : Eligible r Y) (box : RestrictedBox r Y)
    (ρ : A → A) {j : ℕ} (h : permitted r t j) :
    0 ≤ value W Y t (weight W t ρ j) := by
  have norm : arg W Y t (ρ (Fin.ofNat 3 j)) ∈ Set.Icc (-1:ℝ) 1 :=
    Single.normalized (Certificate.inside rangeOK box _)
  have e := xval W Y t (ρ (Fin.ofNat 3 j))
  unfold value at e
  unfold weight
  split_ifs with a b c
  · simp [value]
  · rw [det_value]
    exact Bern.gram_det hy.1 _ _ _
  · rw [support_value]
    exact hy.2.2.1.supportNonnegative _ _ _ (h c)
  · rw [value,R.val_add,R.val_nat,Nat.cast_one,e]
    linarith only [norm.1]
  · rw [value,R.val_sub,R.val_nat,Nat.cast_one,e]
    exact sub_nonneg.mpr norm.2

#print axioms safe
end
end T20.Chamber.Price.Tri
