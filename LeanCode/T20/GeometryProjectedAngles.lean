import T20.GeometrySupportAngle
import T20.SepAnchors
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
open InnerProductGeometry Real
open scoped RealInnerProductSpace NNReal
noncomputable section
namespace T20.GeometrySupportAngle

def tangent (z v : V) := v-⟪z,v⟫ • z
theorem tangent_inner {z : V} (hz : ‖z‖=1) (u v : V) :
    ⟪tangent z u,tangent z v⟫ = ⟪u,v⟫-⟪z,u⟫*⟪z,v⟫ := by
  simp only [tangent,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq z,hz,real_inner_comm u z]
  ring
theorem tangent_norm {z v : V} (hz : ‖z‖=1) (hv : ‖v‖=1) :
    ‖tangent z v‖=√(1-⟪z,v⟫^2) := by
  rw [←Real.sqrt_sq (norm_nonneg (tangent z v)),←real_inner_self_eq_norm_sq,tangent_inner hz,
    real_inner_self_eq_norm_sq,hv]
  simp [sq]
theorem tangent_ne {z v : V} (hz : ‖z‖=1) (hv : ‖v‖=1) (p : |⟪z,v⟫|<1) : tangent z v≠0 :=
  norm_ne_zero_iff.mp (by rw [tangent_norm hz hv]; exact (Real.sqrt_pos.mpr
    (by nlinarith only [mul_self_lt_mul_self (abs_nonneg _) p,sq_abs ⟪z,v⟫])).ne')

theorem support_upper {z v n : V} (hz : ‖z‖=1) (hv : ‖v‖=1) (hn : ‖n‖=1) {h s : ℝ}
    (height : h∈Set.Ioo (0:ℝ) 1) (prod : ⟪z,v⟫∈Set.Ico (0:ℝ) h)
    (hs : h≤s) (eq : ⟪n,v⟫=s) (major : ⟪n,z⟫≤s) :
    angle (tangent z v) (tangent z n) ≤ arccos (cosineFloor h ⟪z,v⟫) := by
  have hab : |⟪z,n⟫| ≤ 1 := by simpa [hz,hn] using abs_real_inner_le_norm z n
  have hstrict : |⟪z,n⟫|<1 := by
    rw [abs_lt]
    obtain ⟨l,u⟩ := abs_le.mp hab
    constructor
    · by_contra! H
      have h0 : z+n=0 := norm_eq_zero.mp (by nlinarith only [norm_add_sq_real z n,hz,hn,H,l,norm_nonneg (z+n)])
      have he : n = -z := eq_neg_of_add_eq_zero_right h0
      rw [he,inner_neg_left] at eq
      linarith [prod.1,height.1]
    · by_contra! H
      have h0 : z-n=0 := norm_eq_zero.mp (by nlinarith only [norm_sub_sq_real z n,hz,hn,H,u,norm_nonneg (z-n)])
      rw [← sub_eq_zero.mp h0] at eq
      linarith [prod.2]
  have hf := height_angle height ⟨prod.1,prod.2.trans height.2⟩ hstrict hs
    ((real_inner_comm n z).trans_le major)
  have hp : 0≤1-⟪z,v⟫^2 := by
    nlinarith only [mul_self_lt_mul_self prod.1 (prod.2.trans height.2)]
  have hr : 0≤1-⟪z,n⟫^2 := by nlinarith only [mul_self_lt_mul_self (abs_nonneg _) hstrict,sq_abs ⟪z,n⟫]
  have hc : cosineFloor h ⟪z,v⟫ ≤ Real.cos (angle (tangent z v) (tangent z n)) := by
    rw [cos_angle,tangent_inner hz,tangent_norm hz hv,tangent_norm hz hn,
      real_inner_comm n v,eq,mul_comm (√(1-⟪z,v⟫^2)),←Real.sqrt_mul hr,mul_comm ⟪z,v⟫]
    exact hf
  simpa only [arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] using arccos_le_arccos hc

theorem surrounds {x y z : V} {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0<c)
    (hz : z≠0) (he : a • x+b • y+c • z=0) :
    angle x y + angle y z + angle z x=2*π := by
  have eq : a • x+b • y = -(c • z) := eq_neg_of_add_eq_zero_left he
  have hmem : -(c • z)∈Submodule.span ℝ≥0 {x,y} := by
    rw [Submodule.mem_span_pair]
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,eq⟩
  have h := angle_eq_angle_add_add_angle_add_of_mem_span (neg_ne_zero.mpr (smul_ne_zero hc.ne' hz)) hmem
  rw [angle_neg_right,angle_neg_left,angle_smul_right_of_pos _ _ hc,angle_smul_left_of_pos _ _ hc,
    angle_comm x z,angle_comm z y] at h
  linarith only [h]

end T20.GeometrySupportAngle
