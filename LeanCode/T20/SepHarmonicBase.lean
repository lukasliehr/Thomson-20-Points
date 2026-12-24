import T20.Minimizer
import CAP.Wsos.Legendre
import Mathlib.Tactic
namespace T20.Packed
open scoped RealInnerProductSpace
theorem inner_xyz (x y : V) : ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem unit_xyz {x : V} (hx : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  simpa only [inner_xyz, ← sq, hx, one_pow] using (real_inner_self_eq_norm_sq x)

end T20.Packed
namespace T20.Separation
open scoped RealInnerProductSpace
noncomputable def gram (Y : Config) (i j : Fin 20) := inner ℝ (Y i) (Y j)
end T20.Separation

/-!
Legendre addition for the degrees in the separation tables.
We use the real and imaginary parts of powers of the last two coordinates.
-/
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace T20.Separation

/-- Real and imaginary parts of (a + b i)^m. -/
def spin (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | m+1 => (a * (spin a b m).1 - b * (spin a b m).2,
            b * (spin a b m).1 + a * (spin a b m).2)

def phase (m : ℕ) (x y : V) :=
  (spin (x 1) (x 2) m).1 * (spin (y 1) (y 2) m).1 +
  (spin (x 1) (x 2) m).2 * (spin (y 1) (y 2) m).2

def planar (x y : V) := x 1 * y 1 + x 2 * y 2

theorem phase_zero (x y : V) : phase 0 x y = 1 := by simp [phase,spin]
theorem phase_one (x y : V) : phase 1 x y = planar x y := by simp [phase,spin,planar]

theorem phase_rec (x y : V) (m : ℕ) : phase (m+2) x y =
    2 * planar x y * phase (m+1) x y -
      ((x 1^2 + x 2^2)*(y 1^2 + y 2^2)) * phase m x y := by
  simp only [phase,spin,planar]
  ring

theorem phase_rec_unit {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (m : ℕ) :
    phase (m+2) x y = 2 * planar x y * phase (m+1) x y -
      ((1 - x 0^2)*(1 - y 0^2)) * phase m x y := by
  rw [phase_rec, show x 1^2 + x 2^2 = 1 - x 0^2 by linarith [Packed.unit_xyz hx],
    show y 1^2 + y 2^2 = 1 - y 0^2 by linarith [Packed.unit_xyz hy]]

theorem phase_quad (Y : Config) (a : Fin 20 → ℝ) (m : ℕ) :
    0 ≤ ∑ i, ∑ j, a i * a j * phase m (Y i) (Y j) := by
  simp only [phase, mul_add, sum_add_distrib]
  rw [← CAP.Wsos.sum_sq_eq a (fun i => (spin (Y i 1) (Y i 2) m).1),
      ← CAP.Wsos.sum_sq_eq a (fun i => (spin (Y i 1) (Y i 2) m).2)]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

def PosKernel (k : Fin 20 → Fin 20 → ℝ) : Prop :=
  ∀ a : Fin 20 → ℝ, 0 ≤ ∑ i, ∑ j, a i * a j * k i j

theorem PosKernel.add {f g : Fin 20 → Fin 20 → ℝ}
    (hf : PosKernel f) (hg : PosKernel g) : PosKernel (fun i j => f i j + g i j) :=
  fun a => by simpa only [mul_add, sum_add_distrib] using add_nonneg (hf a) (hg a)

theorem phase_psd (Y : Config) (m : ℕ) (f : ℝ → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    PosKernel (fun i j => d * f (Y i 0) * f (Y j 0) * phase m (Y i) (Y j)) := by
  intro a
  refine le_of_le_of_eq (mul_nonneg hd (phase_quad Y (fun i => a i * f (Y i 0)) m)) ?_
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring


theorem PosKernel.scale {k : Fin 20 → Fin 20 → ℝ} (hk : PosKernel k) {d : ℝ} (hd : 0 ≤ d) :
    PosKernel (fun i j => d*k i j) := by
  intro a
  refine le_of_le_of_eq (mul_nonneg hd (hk a)) ?_
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem PosKernel.congr {f g : Fin 20 → Fin 20 → ℝ} (hf : PosKernel f) (he : ∀ i j, g i j = f i j) :
    PosKernel g :=
  (funext (fun i => funext (he i))) ▸ hf

end T20.Separation
