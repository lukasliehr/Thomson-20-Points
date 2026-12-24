import T20.Stationary
import CAP.Wsos.Legendre
namespace T20.Harmonic
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace

def dot3 (x y : V) : ℝ := x 0*y 0+x 1*y 1+x 2*y 2
def leg (k : ℕ) (u : ℝ) : ℝ := CAP.Wsos.qV u 1 k / (k.factorial:ℝ)
private theorem norm_coords (Y : Config) {i : Fin 20} (hu : ‖Y i‖=1) :
    (Y i 0)^2+(Y i 1)^2+(Y i 2)^2=1 := by
  have h := EuclideanSpace.real_norm_sq_eq (Y i)
  rw [Fin.sum_univ_three,hu] at h
  simpa using h.symm

theorem dot3_inner (x y : V) : dot3 x y = inner ℝ x y := by
  simp only [dot3,PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]

theorem leg_one (k : ℕ) (hk : k ≤ 8) : leg k 1 = 1 := by
  interval_cases k <;> norm_num [leg,CAP.Wsos.qV,CAP.Wsos.qPair,Nat.factorial]

theorem weighted_nonneg (Y : Config) (hu : ∀ i, ‖Y i‖=1) (k : ℕ) (hk : k ≤ 8) (a : Fin 20 → ℝ) :
    0 ≤ ∑ i, ∑ j, a i*a j*leg k (dot3 (Y i) (Y j)) := by
  have h := CAP.Wsos.qV_quad_nonneg k hk a (fun i => Y i 0) (fun i => Y i 1) (fun i => Y i 2)
  simp only [norm_coords Y (hu _), mul_one] at h
  simp only [leg,dot3,← mul_div_assoc,← sum_div]
  exact div_nonneg h (Nat.cast_nonneg _)

def gram {n : ℕ} (A : Fin n → Fin 20 → ℝ) (i j : Fin 20) : ℝ := ∑ r,A r i * A r j

theorem gram_nonneg {n : ℕ} (Y : Config) (hu : ∀ i, ‖Y i‖=1) (k : ℕ) (hk : k≤8)
    (A : Fin n → Fin 20 → ℝ) :
    0 ≤ ∑ i, ∑ j, gram A i j * leg k (dot3 (Y i) (Y j)) := by
  have h : 0 ≤ ∑ r, ∑ i, ∑ j, A r i*A r j*leg k (dot3 (Y i) (Y j)) :=
    sum_nonneg fun r _ => weighted_nonneg Y hu k hk (A r)
  unfold gram
  simp only [sum_mul]
  calc
    0 ≤ _ := h
    _ = ∑ i, ∑ r, ∑ j, A r i*A r j*leg k (dot3 (Y i) (Y j)) := sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_comm

def bandKernel (Y : Config) (ranks : Fin 6 → ℕ) (A : (k : Fin 6) → Fin (ranks k) → Fin 20 → ℝ)
    (i j : Fin 20) : ℝ := ∑ k, gram (A k) i j * leg (k.val+1) (dot3 (Y i) (Y j))

theorem harmonic_budget (Y : Config) (hy : admissible Y) (ranks : Fin 6 → ℕ)
    (A : (k : Fin 6) → Fin (ranks k) → Fin 20 → ℝ) :
    0 ≤ ∑ i, ∑ j, bandKernel Y ranks A i j := by
  have h : 0 ≤ ∑ k : Fin 6, ∑ i, ∑ j, gram (A k) i j * leg (k.val+1) (dot3 (Y i) (Y j)) :=
    sum_nonneg fun k _ => gram_nonneg Y hy.2 _ (by have := k.isLt; omega) (A k)
  unfold bandKernel
  calc
    0 ≤ _ := h
    _ = ∑ i, ∑ k : Fin 6, ∑ j, gram (A k) i j * leg (k.val+1) (dot3 (Y i) (Y j)) := sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_comm
#print axioms harmonic_budget
end
end T20.Harmonic
