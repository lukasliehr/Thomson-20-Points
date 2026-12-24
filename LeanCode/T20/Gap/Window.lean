import T20.Gap.Correction
import T20.SepBernBox

noncomputable section
namespace T20.Gap.Marked
open T20.Crossing (R)
open T20.GapOrdinary

structure Axis where
  start : ℕ
  step : ℕ
  den : ℕ

namespace Axis

def param (p : Axis) (x : ℝ) := (p.start + (p.step:ℝ)*x) / (p.den:ℝ)
def code (p : Axis) (i : Fin 3) :=
  R.divide (R.nat p.start + R.nat p.step * R.onevar i) p.den

/-- Only the covering endpoints need rounding. The actual chord is exact. -/
structure Covers (p : Axis) (l u : ℝ) : Prop where
  den : 0 < p.den
  step : 0 < p.step
  start : 0 < p.start
  left : (p.start:ℝ)^2 ≤ (p.den:ℝ)^2*(2-2*u)
  right : (p.den:ℝ)^2*(2-2*l) ≤ ((p.start:ℝ)+p.step)^2

theorem code_val {p : Axis} {l u : ℝ} (cov : p.Covers l u) (i : Fin 3) (x y z : ℝ) :
    (p.code i).val x y z = p.param (![x,y,z] i) := by
  simp only [code,param,R.val_div _ _ cov.den,R.val_add,R.val_mul,R.val_var,R.val_nat]

theorem cover {p : Axis} {l u t : ℝ} (cov : p.Covers l u) (ht : t ∈ Set.Icc l u) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, 0 < p.param x ∧ productAt (p.param x) = t := by
  have pd : (0:ℝ)<p.den := by exact_mod_cast cov.den
  have ps : (0:ℝ)<p.step := by exact_mod_cast cov.step
  have pa : (0:ℝ)<p.start := by exact_mod_cast cov.start
  have low : (p.start:ℝ)^2 ≤ (p.den:ℝ)^2*(2-2*t) := cov.left.trans
    (mul_le_mul_of_nonneg_left (by linarith only [ht.2]) (sq_nonneg _))
  have high : (p.den:ℝ)^2*(2-2*t) ≤ ((p.start:ℝ)+p.step)^2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [ht.1]) (sq_nonneg _)).trans cov.right
  have pos : 0 < 2-2*t :=
    pos_of_mul_pos_right ((pow_pos pa 2).trans_le low) (sq_nonneg _)
  let c := Real.sqrt (2-2*t)
  have cp : 0 < c := Real.sqrt_pos.mpr pos
  have sq : c^2=2-2*t := Real.sq_sqrt pos.le
  rw [←sq,←mul_pow] at low high
  have lo := le_of_sq_le_sq low (mul_pos pd cp).le
  have hi := le_of_sq_le_sq high (add_pos pa ps).le
  refine ⟨((p.den:ℝ)*c-p.start)/p.step,
    ⟨div_nonneg (sub_nonneg.mpr lo) ps.le,(div_le_one ps).mpr (by linarith only [hi])⟩,?_⟩
  rw [param,mul_div_cancel₀ _ ps.ne',add_sub_cancel, mul_div_cancel_left₀ _ pd.ne']
  exact ⟨cp,by unfold productAt;linarith only [sq]⟩

#print axioms cover
end Axis
end T20.Gap.Marked
