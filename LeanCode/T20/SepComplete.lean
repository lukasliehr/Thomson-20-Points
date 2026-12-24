import T20.SepHarmonic
import T20.SepAxes

/-! Move to the frame of the two angle bisectors and use the completed squares. -/
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace T20.Separation

theorem complete (P : Support) (f : ℝ → ℝ) (h₀ c : ℝ)
    {lo hi : ℝ} (hlo : -1 < lo) (hhi : hi < 1)
    (hf : ∀ Y, admissible Y → ∀ k l, k ≠ l → f (gram Y k l) ≤ ‖Y k - Y l‖⁻¹)
    (hk : ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 → P.kernel x y = f ⟪x,y⟫ - h₀) :
    (induced P c h₀ (f 1)).completion lo hi := by
  intro Y hy i j hij ht
  exact
    let ⟨g,hg⟩ := anchor_axes hy
      (show gram Y i j ∈ Set.Ioo (-1:ℝ) 1 from ⟨hlo.trans_le ht.1, ht.2.trans_lt hhi⟩)
    have hz : admissible (g ∘ Y) :=
      ⟨g.injective.comp hy.1, fun k => (g.norm_map (Y k)).trans (hy.2 k)⟩
    have h := better_weight hz hy (gram_map Y g) P f h₀ (hf Y hy) hk hij (gram Y i j)
    by simpa only [Function.comp_apply, (hg _).1, (hg _).2, induced] using h
end T20.Separation
