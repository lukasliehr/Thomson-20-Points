import T20.GapOrdinary.Radial

noncomputable section
namespace T20.GapOrdinary.Enclose
open T20.Crossing (R)
open T20.Separation.Poly

def basis (l h : R) : List ℕ → R
  | [] => R.nat 0
  | c::cs => R.nat c * h^cs.length + l * basis l h cs

theorem basis_nonneg {l h : R} {x : ℝ} (hl : 0 ≤ l.val x 0 0) (hh : 0 ≤ h.val x 0 0)
    (cs : List ℕ) : 0 ≤ (basis l h cs).val x 0 0 := by
  induction cs with
  | nil => simp [basis, R.val_nat]
  | cons c cs ih =>
    rw [basis, R.val_add, R.val_mul, R.val_pow, R.val_nat, R.val_mul]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh _)) (mul_nonneg hl ih)

inductive Cover where
  | leaf (D : ℕ) (coeffs : List ℕ)
  | halves (left right : Cover)

def check (w : R) : Cover → ℕ → ℕ → Bool
  | .leaf d cs, b, k =>
      let center := R.nat b * R.onevar 0
      Nat.ble 1 d && signedCheck R.zeroParams 0 0
        (R.nat d * w - basis (center - R.nat k) (R.nat (k+1) - center) cs).num
  | .halves l r, b, k =>
      check w l (2*b) (2*k) && check w r (2*b) (2*k+1)

theorem leaves {w : R} (t : Cover) (b k : ℕ) (h : check w t b k = true)
    (x : ℝ) (hl : (k:ℝ) ≤ b*x) (hh : (b:ℝ)*x ≤ k+1) : 0 ≤ w.val x 0 0 := by
  induction t generalizing b k with
  | leaf d cs =>
    let c := R.nat b * R.onevar 0
    have hd : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1)
    have left : 0 ≤ (c - R.nat k).val x 0 0 := by
      simpa only [c, R.val_sub, R.val_mul, R.val_var, R.val_nat, Matrix.cons_val_zero] using
        sub_nonneg.mpr hl
    have right : 0 ≤ (R.nat (k+1) - c).val x 0 0 := by
      simpa only [c, R.val_sub, R.val_mul, R.val_var, R.val_nat, Matrix.cons_val_zero,
        Nat.cast_add,Nat.cast_one] using sub_nonneg.mpr hh
    have Z := R.zero_sound (a:=R.nat d * w - basis (c-R.nat k) (R.nat (k+1)-c) cs)
      (signed_sound (Bool.and_eq_true_iff.mp h).2) x 0 0
    rw [R.val_sub, sub_eq_zero, R.val_mul, R.val_nat] at Z
    exact nonneg_of_mul_nonneg_right (Z.symm ▸ basis_nonneg left right cs) hd
  | halves l r il ir =>
    rcases le_total (2*(b:ℝ)*x) (2*k+1) with hlr | hrl
    · exact il _ _ (Bool.and_eq_true_iff.mp h).1 (by push_cast; linarith)
        (by push_cast; linarith)
    · exact ir _ _ (Bool.and_eq_true_iff.mp h).2 (by push_cast; linarith)
        (by push_cast; linarith)

theorem nonneg {w : R} (t : Cover) (h : check w t 1 0 = true)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ w.val x 0 0 :=
  leaves t 1 0 h x (by simpa using hx.1) (by simpa using hx.2)
#print axioms nonneg
end T20.GapOrdinary.Enclose
