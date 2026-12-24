import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
namespace T20.TerminalChebyshev
open Polynomial

def slot (w word : Nat) : ℤ := ((word%2^w : Nat) : ℤ) - (2^(w-1) : Nat)
def mass (w : Nat) : Nat → Nat → ℤ
  | 0,_ => 0
  | n+1,c => |slot w c| + mass w n (c/2^w)

noncomputable def mode (n : Nat) (x : ℝ) := (Chebyshev.T ℝ (n:ℤ)).eval x

theorem mode_bound (n : Nat) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |mode n x| ≤ 1 := by
  unfold mode
  rw [← Real.cos_arccos hx.1 hx.2, Chebyshev.T_real_cos]
  exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

noncomputable def tail (w : Nat) (x y z : ℝ) : Nat → Nat → Nat → ℝ
  | 0,_,_ => 0
  | n+1,c,e =>
      (slot w c : ℝ)*(mode (e%64) x*mode ((e/64)%64) y*mode ((e/4096)%64) z) +
      tail w x y z n (c/2^w) (e/262144)

theorem tail_lower (w n c e : Nat) {x y z : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    -(mass w n c : ℝ) ≤ tail w x y z n c e := by
  induction n generalizing c e with
  | zero => simp [tail,mass]
  | succ n ih =>
    have ht : |mode (e%64) x*mode ((e/64)%64) y*mode ((e/4096)%64) z| ≤ 1 := by
      rw [abs_mul,abs_mul]
      simpa only [mul_one] using mul_le_mul
        (mul_le_mul (mode_bound _ hx) (mode_bound _ hy) (abs_nonneg _) zero_le_one)
        (mode_bound _ hz) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1*1)
    have h : |(slot w c : ℝ)*(mode (e%64) x*mode ((e/64)%64) y*mode ((e/4096)%64) z)| ≤ |(slot w c : ℝ)| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left ht (abs_nonneg (slot w c : ℝ))
    simp only [mass,tail,Int.cast_add,Int.cast_abs,neg_add_rev]
    linarith only [ih (c/2^w) (e/262144), (abs_le.mp h).1]

structure Row where
  size : Nat
  width : Nat
  denominator : Nat
  constant : Int
  coefficients : Nat
  exponents : Nat

noncomputable def Row.eval (R : Row) (x y z : ℝ) : ℝ :=
  ((R.constant : ℝ) + tail R.width x y z R.size R.coefficients R.exponents)/R.denominator

theorem bound_sound (R : Row) (b : Int) (hd : 0 < R.denominator)
    (hc : b * (R.denominator : Int) ≤ (R.constant - mass R.width R.size R.coefficients)*10^24)
    {x y z : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) : (b : ℝ)/10^24 ≤ R.eval x y z := by
  have h : (b : ℝ)*(R.denominator : ℝ) ≤
      ((R.constant : ℝ) - (mass R.width R.size R.coefficients : ℝ))*10^24 := by exact_mod_cast hc
  rw [Row.eval,div_le_div_iff₀ (by norm_num : 0 < (10:ℝ)^24) (by exact_mod_cast hd)]
  linarith only [h,tail_lower R.width R.size R.coefficients R.exponents hx hy hz]
end T20.TerminalChebyshev
