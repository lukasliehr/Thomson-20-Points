import T20.GridSupport
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic
namespace T20.Interpolation
noncomputable section
open Set
/-- A pointwise lower second-derivative bound gives an upper interpolation
error over the entire closed cell. -/
theorem upper_error (f f₁ f₂ : ℝ → ℝ) {a b s M : ℝ} (hab : a ≤ b)
    (hs : s ∈ Icc 0 1) (hm : 0 ≤ M)
    (h₁ : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Icc a b, HasDerivAt f₁ (f₂ x) x)
    (bound : ∀ x ∈ Icc a b, -M ≤ f₂ x) :
    f (GridSupport.lerp s a b) ≤ GridSupport.lerp s (f a) (f b) + M*(b-a)^2/8 := by
  let F := fun x => f x + (M/2)*x^2
  let F₁ := fun x => f₁ x + M*x
  have first (x) (hx : x ∈ Icc a b) : HasDerivAt F (F₁ x) x := by
    apply (HasDerivAt.fun_add (h₁ x hx) (HasDerivAt.const_mul (M/2) ((hasDerivAt_id' x).pow 2))).congr_deriv
    norm_num [F₁] <;> ring
  have second (x) (hx : x ∈ Icc a b) : HasDerivAt F₁ (f₂ x+M) x := by
    exact (HasDerivAt.fun_add (h₂ x hx) (HasDerivAt.const_mul M (hasDerivAt_id' x))).congr_deriv (by ring)
  have convex : ConvexOn ℝ (Icc a b) F := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
    (fun x hx => (first x hx).continuousAt.continuousWithinAt)
    (fun x hx => (first x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (second x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => by linarith only [bound x (interior_subset hx)])
  have interp := convex.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  change f ((1-s)*a+s*b)+(M/2)*((1-s)*a+s*b)^2 ≤
    (1-s)*(f a+(M/2)*a^2)+s*(f b+(M/2)*b^2) at interp
  unfold GridSupport.lerp
  nlinarith only [interp,mul_nonneg hm (sq_nonneg ((2*s-1)*(b-a)))]

theorem lower_error (f f₁ f₂ : ℝ → ℝ) {a b s M : ℝ} (hab : a ≤ b)
    (hs : s ∈ Icc 0 1) (hm : 0 ≤ M)
    (h₁ : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Icc a b, HasDerivAt f₁ (f₂ x) x)
    (bound : ∀ x ∈ Icc a b, f₂ x ≤ M) :
    GridSupport.lerp s (f a) (f b) - M*(b-a)^2/8 ≤ f (GridSupport.lerp s a b) := by
  have h := upper_error (fun x => -f x) (fun x => -f₁ x) (fun x => -f₂ x) hab hs hm
    (fun x hx => (h₁ x hx).fun_neg) (fun x hx => (h₂ x hx).fun_neg)
    (fun x hx => neg_le_neg (bound x hx))
  unfold GridSupport.lerp at h ⊢
  linarith only [h]
#print axioms upper_error
end
end T20.Interpolation
