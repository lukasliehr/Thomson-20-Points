import T20.GapOrdinary.Approximation

noncomputable section
namespace T20.GapOrdinary.Enclose
open T20.Crossing (R)
open Gap

def force (w : Witness) :=
  R.nat 6 * multR w (R.nat 1 - R.nat 2 * R.onevar 0)

def Small (w : Witness) :=
  ∀ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 → |multiplier w (point u)| ≤ 1/6

theorem force_val (w : Witness) (u : ℝ) :
    (force w).val u 0 0 = 6 * multiplier w (point u) := by
  have e : (R.nat 1 - R.nat 2 * R.onevar 0).val u 0 0 = arg (point u) := by
    simp only [point, arg, R.val_sub, R.val_mul, R.val_nat, R.val_var,
      Nat.cast_ofNat, Nat.cast_one, Matrix.cons_val_zero]
    ring
  rw [force,R.val_mul,R.val_nat, Nat.cast_ofNat,mult_val w e]

theorem small {w : Witness} (l r : Cover)
    (hl : check (R.nat 1 + force w) l 1 0 = true)
    (hr : check (R.nat 1 - force w) r 1 0 = true) : Small w := by
  intro u hu
  have a := nonneg l hl u hu
  have b := nonneg r hr u hu
  rw [R.val_add, R.val_nat, Nat.cast_one, force_val] at a
  rw [R.val_sub, R.val_nat, Nat.cast_one, force_val] at b
  rw [abs_le]
  constructor <;> linarith
#print axioms small
end T20.GapOrdinary.Enclose
