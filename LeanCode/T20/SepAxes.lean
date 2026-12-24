import T20.SepBands
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open Real Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Separation

theorem align_two {x y p q : V} (hx : ‖x‖ = ‖p‖) (hy : ‖y‖ = ‖q‖)
    (hxy : ⟪x,y⟫ = 0) (hpq : ⟪p,q⟫ = 0) :
    ∃ g : V ≃ₗᵢ[ℝ] V, g x = p ∧ g y = q := by
  let g := reflection (ℝ ∙ (x-p))ᗮ
  exact
    have hgp : g x = p := reflection_sub hx
    have he : p ∈ (ℝ ∙ (g y-q))ᗮ :=
      mem_orthogonal_singleton_iff_inner_left.mpr
        (by rw [inner_sub_right,hpq,← hgp,g.inner_map_map,hxy,sub_zero])
    ⟨g.trans (reflection (ℝ ∙ (g y-q))ᗮ),
      (congrArg (reflection (ℝ ∙ (g y-q))ᗮ) hgp).trans (reflection_mem_subspace_eq_self he),
      by rw [LinearIsometryEquiv.trans_apply]; exact reflection_sub (v := g y) (w := q) ((g.norm_map y).trans hy)⟩

def leftAxis (t : ℝ) : V := !₂[√(2+2*t),0,0]
def rightAxis (t : ℝ) : V := !₂[0,√(2-2*t),0]

theorem left_len {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x+y‖ = ‖leftAxis ⟪x,y⟫‖ := by
  simp [leftAxis, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  exact congrArg Real.sqrt (by rw [Packed.inner_xyz]; linear_combination Packed.unit_xyz hx + Packed.unit_xyz hy)

theorem right_len {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x-y‖ = ‖rightAxis ⟪x,y⟫‖ := by
  simp [rightAxis, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  exact congrArg Real.sqrt (by rw [Packed.inner_xyz]; linear_combination Packed.unit_xyz hx + Packed.unit_xyz hy)

theorem perpendicular {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x+y,x-y⟫ = 0 := by
  simp [inner_add_left,inner_sub_right,hx,hy,real_inner_comm x y]
  ring

theorem anchor_axes {Y : Config} (hy : admissible Y) {i j : Label}
    (ht : gram Y i j ∈ Set.Ioo (-1:ℝ) 1) :
    ∃ g : V ≃ₗᵢ[ℝ] V, ∀ k,
      (g (Y k)) 0 = (gram Y i k + gram Y j k) / √(2+2*gram Y i j) ∧
      (g (Y k)) 1 = (gram Y i k - gram Y j k) / √(2-2*gram Y i j) := by
  obtain ⟨g, hg, hg'⟩ := align_two (left_len (hy.2 i) (hy.2 j))
    (right_len (hy.2 i) (hy.2 j)) (perpendicular (hy.2 i) (hy.2 j))
    (by simp [leftAxis, rightAxis, Packed.inner_xyz])
  refine ⟨g,fun k => ?_⟩
  have h₁ := g.inner_map_map (Y i+Y j) (Y k)
  have h₂ := g.inner_map_map (Y i-Y j) (Y k)
  exact ⟨(eq_div_iff (Real.sqrt_pos.mpr (by linarith [ht.1] : 0 < 2+2*gram Y i j)).ne').mpr
      (by simpa [hg, inner_add_left, leftAxis, gram, Packed.inner_xyz, mul_comm] using h₁),
    (eq_div_iff (Real.sqrt_pos.mpr (by linarith [ht.2] : 0 < 2-2*gram Y i j)).ne').mpr
      (by simpa [hg', inner_sub_left, rightAxis, gram, Packed.inner_xyz, mul_comm] using h₂)⟩

end T20.Separation
