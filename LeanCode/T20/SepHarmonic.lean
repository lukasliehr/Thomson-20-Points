import T20.SepBands

/-! A finite sum of Legendre components gives a lower bound with a linear term. -/
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace T20.Separation

/-- The real part of the mth projected power from just two coordinates.
The squared third coordinate is eliminated using the unit sphere equation. -/
def radial (u v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => v
  | m+2 => 2*v*radial u v (m+1) - (1-u^2)*radial u v m

theorem spin_ref (m : ℕ) : spin 1 0 m = (1,0) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [spin, ih]

theorem phase_ref (x : V) (m : ℕ) :
    phase m x !₂[0,1,0] = (spin (x 1) (x 2) m).1 := by
  simp [phase,spin_ref]

theorem radial_eq {x : V} (hx : ‖x‖ = 1) (m : ℕ) :
    radial (x 0) (x 1) m = phase m x !₂[0,1,0] := by
  induction m using Nat.twoStepInduction with
  | zero => simp [phase_zero, radial]
  | one => simp [phase_one, planar, radial]
  | more m h0 h1 =>
    have hp : ‖(!₂[0,1,0] : V)‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [radial, h0, h1, phase_rec_unit hx hp m, planar]

structure Support where
  kernel : V → V → ℝ
  linear : ℝ → ℝ → ℝ → ℝ
  cost : ℝ → ℝ
  good : ∀ (Y : Config), admissible Y → ∀ (s : Finset Label) (t : ℝ),
    2 * (∑ i ∈ s, linear t (Y i 0) (Y i 1)) - 2 * cost t ≤
      ∑ i ∈ s, ∑ j ∈ s, kernel (Y i) (Y j)

def Support.add (p q : Support) : Support where
  kernel x y := p.kernel x y + q.kernel x y
  linear t u v := p.linear t u v + q.linear t u v
  cost t := p.cost t + q.cost t
  good Y hy s t := by
    simp only [sum_add_distrib]
    linarith only [p.good Y hy s t, q.good Y hy s t]

theorem complete_square (a b c d : ℝ) (hd : 0 < d) :
    2*(a*b) - 2*(a^2/(2*d)) ≤ d * (b^2 + c^2) := by
  field_simp
  linarith only [sq_nonneg (d*b-a), sq_nonneg (d*c)]

theorem two_squares (Y : Config) (s : Finset Label) (f : ℝ → ℝ) (m : ℕ) :
    (∑ i ∈ s, f (Y i 0) * (spin (Y i 1) (Y i 2) m).1)^2 +
      (∑ i ∈ s, f (Y i 0) * (spin (Y i 1) (Y i 2) m).2)^2 =
    ∑ i ∈ s, ∑ j ∈ s, f (Y i 0) * f (Y j 0) * phase m (Y i) (Y j) := by
  simp only [sq, sum_mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold phase; ring

def atom (m : ℕ) (f : ℝ → ℝ) (d : ℝ) (hd : 0 < d) (w : ℝ → ℝ) : Support where
  kernel x y := d * (f (x 0) * f (y 0) * phase m x y)
  linear t u v := w t * (f u * radial u v m)
  cost t := (w t)^2 / (2*d)
  good Y hy s t := by
    simp only [radial_eq (hy.2 _), phase_ref, ← mul_sum]
    rw [← two_squares]
    exact complete_square _ _ _ _ hd


def induced (P : Support) (c h₀ h₁ : ℝ) : AnchorWitness where
  c := c
  base t := 153*h₀ - 18/2*(h₁-h₀) - P.cost t
  lin t r s := P.linear t ((r+s)/Real.sqrt (2+2*t)) ((r-s)/Real.sqrt (2-2*t))

theorem row_weight {Y : Config} (hy : admissible Y) (s : Finset Label)
    (f : ℝ → ℝ) (hf : ∀ k l, k ≠ l → f (gram Y k l) ≤ ‖Y k - Y l‖⁻¹) (h₀ : ℝ) :
    ∑ k ∈ s, ∑ l ∈ s, (f (gram Y k l) - h₀) ≤
      (∑ k ∈ s, ∑ l ∈ s, ‖Y k - Y l‖⁻¹) + (s.card:ℝ) * f 1 - (s.card:ℝ)^2*h₀ := by
  have h (k l : Label) : f (gram Y k l) ≤ ‖Y k - Y l‖⁻¹ +
      (if k=l then f 1 else 0) := by
    by_cases e : k = l
    · simp [e, gram_one hy]
    · simpa [e] using hf _ _ e
  have hv (k : Label) (hk : k ∈ s) :
      ∑ l ∈ s, f (gram Y k l) ≤ (∑ l ∈ s, ‖Y k - Y l‖⁻¹) + f 1 := by
    simpa [sum_add_distrib, hk] using sum_le_sum (s := s) (fun l _ => h k l)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, sq, mul_assoc]
  exact sub_le_sub (by simpa only [sum_add_distrib, sum_const, nsmul_eq_mul] using sum_le_sum hv) le_rfl


theorem restricted_weight {Y : Config} (hy : admissible Y) (f : ℝ → ℝ)
    (hf : ∀ k l, k ≠ l → f (gram Y k l) ≤ ‖Y k - Y l‖⁻¹)
    {i j : Label} (hij : i ≠ j) (h₀ : ℝ) :
    (∑ k ∈ others i j, ∑ l ∈ others i j, (f (gram Y k l) - h₀)) ≤
    2 * restEnergy Y i j + 18 * f 1 - 18^2 * h₀ := by
  simpa only [restEnergy, others_card hij, Nat.cast_ofNat, show ∀ x : ℝ, 2*(x/2) = x from fun x => by ring] using row_weight hy (others i j) f hf h₀

theorem better_weight {Z Y : Config} (hz : admissible Z) (hy : admissible Y)
    (he : gram Z = gram Y) (P : Support) (f : ℝ → ℝ) (h₀ : ℝ)
    (hf : ∀ k l, k ≠ l → f (gram Y k l) ≤ ‖Y k - Y l‖⁻¹)
    (hk : ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 → P.kernel x y = f ⟪x,y⟫ - h₀)
    {i j : Label} (hij : i ≠ j) (t : ℝ) :
    153*h₀ - 18/2*(f 1 - h₀) - P.cost t +
      (∑ k ∈ others i j, P.linear t (Z k 0) (Z k 1)) ≤ restEnergy Y i j := by
  have h (k l : Label) : P.kernel (Z k) (Z l) = f (gram Y k l) - h₀ := by
    rw [hk _ _ (hz.2 k) (hz.2 l), ← he, gram]
  have hl := P.good Z hz (others i j) t
  simp only [h] at hl
  linarith only [hl, restricted_weight hy f hf hij h₀]
end T20.Separation
