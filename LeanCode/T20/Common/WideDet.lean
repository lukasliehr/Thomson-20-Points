import T20.HullEdgesDisjoint
import T20.PhysicalOrientation
open scoped RealInnerProductSpace
namespace T20.Common
open T20.CaseGeometry
noncomputable section
private theorem segment {x a b : ℝ} (hx : x ∈ Set.Icc (0.296:ℝ) 0.778)
    (l : 0 < a+b*0.296-0.296^2) (r : 0 < a+b*0.778-0.778^2) :
    0 < a+b*x-x^2 := by
  have le := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  rcases hx.1.eq_or_lt with e|p
  · rw [←e];exact l
  linarith only [le,mul_pos (sub_pos.mpr p) r,mul_nonneg (sub_nonneg.mpr hx.2) l.le]

private theorem lens_pos {x y z : ℝ} (hx : x∈Set.Icc (0.296:ℝ) 0.778)
    (hy : y∈Set.Icc (0.296:ℝ) 0.778) (hz : z∈Set.Icc (0.296:ℝ) 0.778) :
    0 < 1-x^2-y^2-z^2+2*x*y*z := by
  have line (s t : ℝ) (hs : s=0.296 ∨ s=0.778) (ht : t=0.296 ∨ t=0.778) :
      0 < 1-s^2-t^2+2*s*t*z-z^2 := by
    apply segment hz
    all_goals rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num
  have plane (s : ℝ) (hs : s=0.296 ∨ s=0.778) : 0 < 1-s^2-z^2+2*s*z*y-y^2 := by
    apply segment hy
    · linarith only [line s 0.296 hs (.inl rfl)]
    · linarith only [line s 0.778 hs (.inr rfl)]
  have t : 0 < 1-y^2-z^2+2*y*z*x-x^2 := by
    apply segment hx
    · linarith only [plane 0.296 (.inl rfl)]
    · linarith only [plane 0.778 (.inr rfl)]
  linarith only [t]

theorem triangle_ne {x y z : V} (ha : ‖x‖=1) (hb : ‖y‖=1) (hc : ‖z‖=1)
    (hx : ⟪x,y⟫∈Set.Icc (0.296:ℝ) 0.778) (hy : ⟪x,z⟫∈Set.Icc (0.296:ℝ) 0.778)
    (hz : ⟪y,z⟫∈Set.Icc (0.296:ℝ) 0.778) : sideMap x y z ≠ 0 := by
  change PhysicalFace.oriented x y z ≠ 0
  intro h
  have e := PhysicalFace.oriented_sq x y z ha hb hc
  rw [h] at e
  linarith only [e,lens_pos hx hy hz]


#print axioms triangle_ne
end
end T20.Common
