module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import CAP.PSD.Sound

/-!
# E12, local minimality: from positive definiteness to a quantitative bound

E12 is a composite element. Its computational statements are instances of E2: a quadratic form
is positive definite with a margin, and the norms of the forms of higher order are bounded, all
by exact tests of positive definiteness. This file contains the statement that connects such a
test with the enclosed matrix.

**Theorem** (`CAP.LocalMin.quad_lower_of_posDef`). Let `G` be a positive definite real matrix, and
let `H` be a real matrix such that `D • H - G - (D * lam) • 1` has Frobenius norm at most `D * eps`,
with `D > 0` and `eps ≥ 0`. Then `xᵀ H x ≥ (lam - eps) * |x|²` for all `x`.

Here `G` is the integer matrix `D • (H₀ - lam • 1)` that the checker of E2 accepts, `H₀` consists of
the midpoints of the enclosed matrix `H`, and `eps` bounds the radii.
-/

@[expose] public section

namespace CAP.LocalMin

open Finset Matrix

theorem quad_lower_of_posDef {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (H : Matrix (Fin n) (Fin n) ℝ) (D lam eps : ℝ) (hD : 0 < D) (heps : 0 ≤ eps)
    (herr : ∑ i, ∑ j, (D * H i j - (G i j + (if i = j then D * lam else 0))) ^ 2 ≤ (D * eps) ^ 2)
    (x : Fin n → ℝ) : (lam - eps) * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * H i j * x j := by
  -- the quadratic form of `G` is nonnegative
  have hGx : 0 ≤ ∑ i, ∑ j, x i * G i j * x j := by
    have e : ∑ i, ∑ j, x i * G i j * x j = star x ⬝ᵥ G *ᵥ x := by
      simp only [dotProduct, mulVec, star_trivial, Pi.star_apply, Finset.mul_sum, mul_assoc]
    rw [e]
    by_cases hx : x = 0
    · subst hx
      simp
    · exact (hG.dotProduct_mulVec_pos hx).le
  obtain ⟨E, hE⟩ : ∃ E : Fin n → Fin n → ℝ,
      E = fun i j => D * H i j - (G i j + (if i = j then D * lam else 0)) := ⟨_, rfl⟩
  have herr' : ∑ i, ∑ j, E i j ^ 2 ≤ (D * eps) ^ 2 := by rw [hE]; exact herr
  -- the Cauchy-Schwarz inequality over the pairs of indices
  have hCS : (∑ i, ∑ j, x i * E i j * x j) ^ 2 ≤ (D * eps) ^ 2 * (∑ i, x i ^ 2) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ) (fun p : Fin n × Fin n => E p.1 p.2)
      (fun p => x p.1 * x p.2)
    rw [sum_product, sum_product, sum_product] at h
    have e1 : ∑ i, ∑ j, E i j * (x i * x j) = ∑ i, ∑ j, x i * E i j * x j :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have e2 : ∑ i : Fin n, ∑ j : Fin n, (x i * x j) ^ 2 = (∑ i, x i ^ 2) ^ 2 := by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e1, e2] at h
    exact h.trans (mul_le_mul_of_nonneg_right herr' (sq_nonneg _))
  have hS : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have habs : |∑ i, ∑ j, x i * E i j * x j| ≤ D * eps * ∑ i, x i ^ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (mul_nonneg hD.le heps) hS) |> fun h => abs_le.mpr h
    rw [mul_pow]
    exact hCS
  -- the three parts of `D • H`
  have hid : D * ∑ i, ∑ j, x i * H i j * x j
      = ∑ i, ∑ j, x i * G i j * x j + D * lam * ∑ i, x i ^ 2 + ∑ i, ∑ j, x i * E i j * x j := by
    have h1 : ∀ i j, D * (x i * H i j * x j)
        = x i * G i j * x j + (if i = j then D * lam * x i ^ 2 else 0) + x i * E i j * x j := by
      intro i j
      rw [hE]
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        ring
      · simp only [hij, if_false]
        ring
    simp only [mul_sum, h1, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [abs_le] at habs
  have hfin : D * ((lam - eps) * ∑ i, x i ^ 2) ≤ D * ∑ i, ∑ j, x i * H i j * x j := by
    rw [hid]
    nlinarith [habs.1, hGx]
  exact le_of_mul_le_mul_left hfin hD

end CAP.LocalMin
