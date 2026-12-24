import T20.Local
import CAP.LocalMin.Sound
import Mathlib.Tactic.NormNum

namespace T20.Numeric

open Finset Matrix
open scoped BigOperators

noncomputable abbrev decoded : Matrix (Fin 60) (Fin 60) ℝ :=
  (CAP.PSD.gram Local.params Local.rows).map (Int.cast : ℤ → ℝ)

/-- Entry enclosures from C03, in the scale of the dyadic matrix of C04. -/
def EntryBounds (B : Matrix (Fin 60) (Fin 60) ℝ) : Prop :=
  ∀ i j, |2^30 * B i j - (decoded i j + (if i = j then 2^30 * 0.0105 else 0))| ≤ 2

private theorem frobenius {B : Matrix (Fin 60) (Fin 60) ℝ} (h : EntryBounds B) :
    ∑ i, ∑ j, (2^30 * B i j - (decoded i j + (if i = j then 2^30 * 0.0105 else 0)))^2
      ≤ ((2:ℝ)^30 * (120/2^30))^2 :=
  calc
    _ ≤ ∑ _i : Fin 60, ∑ _j : Fin 60, (2:ℝ)^2 := Finset.sum_le_sum
      fun i _ => Finset.sum_le_sum fun j _ => sq_le_sq' (abs_le.mp (h i j)).1 (abs_le.mp (h i j)).2
    _ = _ := by norm_num

/-- Quantitative local quadratic-form bound before normalizing a direction. -/
theorem localQuadLower {B : Matrix (Fin 60) (Fin 60) ℝ} (h : EntryBounds B) (x : Fin 60 → ℝ) :
    (0.0105 - 120/2^30) * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * B i j * x j :=
  CAP.LocalMin.quad_lower_of_posDef decoded Local.positive B (2^30) 0.0105 (120/2^30)
    (by norm_num) (by norm_num) (frobenius h) x

/-- A07 with C04 supplied, under only the C03 entrywise enclosure. -/
theorem localUnitLower {B : Matrix (Fin 60) (Fin 60) ℝ} (h : EntryBounds B)
    (x : Fin 60 → ℝ) (hx : ∑ i, x i^2 = 1) :
    0.010 < ∑ i, ∑ j, x i * B i j * x j := by
  simpa only [hx, mul_one] using
    (lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (show (0.010 : ℝ) < 0.0105 - 120/2^30 by norm_num)
      (show 0 < ∑ i, x i^2 from hx.symm ▸ zero_lt_one)) (localQuadLower h x))

#print axioms localUnitLower

end T20.Numeric
