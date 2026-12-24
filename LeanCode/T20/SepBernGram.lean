import T20.SepBernCheck
import T20.SepHarmonicBase

/-! Gram determinants on the sphere. These give the extra hypothesis
for every application of the two-polynomial Bernstein checker. -/
namespace T20.Bern
open T20.Separation
open scoped RealInnerProductSpace
noncomputable section

def det (x y z : ℝ) := 1 + 2*x*y*z - x^2 - y^2 - z^2

theorem sphere_det {p q r : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) :
    0 ≤ det ⟪p,q⟫ ⟪p,r⟫ ⟪q,r⟫ :=
  have h := real_inner_mul_inner_self_le (q - ⟪p,q⟫ • p) (r - ⟪p,r⟫ • p)
  by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq p, real_inner_self_eq_norm_sq q, real_inner_self_eq_norm_sq r, real_inner_comm p q, real_inner_comm p r, hp, hq, hr, det] at h ⊢
    linarith only [h]

theorem gram_det {Y : Config} (ha : admissible Y) (i j k : Fin 20) :
    0 ≤ det (gram Y i j) (gram Y i k) (gram Y j k) :=
  sphere_det (ha.2 i) (ha.2 j) (ha.2 k)

end
end T20.Bern

