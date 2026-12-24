import T20.Candidate
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace T20
noncomputable section
abbrev SymKey := Fin 3 × Bool × Bool
def symSign (s : Bool) : ℝ := if s then -1 else 1
private def cs (j : Fin 3) : ℝ := if j = 0 then 1 else -1/2
private def sn (j : Fin 3) : ℝ := if j = 0 then 0 else if j = 1 then Real.sqrt 3/2 else -Real.sqrt 3/2
private def symLinear (j : Fin 3) (s t : ℝ) : V →ₗ[ℝ] V where
  toFun x := turn j (x 0) (s*x 1) (t*x 2)
  map_add' x y := by
    ext k
    fin_cases k
    · change cs j*(x 0+y 0)-sn j*(s*(x 1+y 1)) = (cs j*x 0-sn j*(s*x 1))+(cs j*y 0-sn j*(s*y 1))
      ring
    · change sn j*(x 0+y 0)+cs j*(s*(x 1+y 1)) = (sn j*x 0+cs j*(s*x 1))+(sn j*y 0+cs j*(s*y 1))
      ring
    · change t*(x 2+y 2) = t*x 2+t*y 2
      ring
  map_smul' c x := by
    ext k
    fin_cases k
    · change cs j*(c*x 0)-sn j*(s*(c*x 1)) = c*(cs j*x 0-sn j*(s*x 1))
      ring
    · change sn j*(c*x 0)+cs j*(s*(c*x 1)) = c*(sn j*x 0+cs j*(s*x 1))
      ring
    · change t*(c*x 2) = c*(t*x 2)
      ring

private theorem sign_sq (s : Bool) : (symSign s)^2 = 1 := by cases s <;> norm_num [symSign]
private def symIsometry (k : SymKey) : V →ₗᵢ[ℝ] V where
  toLinearMap := symLinear k.1 (symSign k.2.1) (symSign k.2.2)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖turn k.1 (x 0) (symSign k.2.1*x 1) (symSign k.2.2*x 2)‖^2 = ‖x‖^2
    rw [turn_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [mul_pow, sign_sq, one_mul]

def symMap (k : SymKey) : V ≃ₗᵢ[ℝ] V := (symIsometry k).toLinearIsometryEquiv rfl

theorem symMap_apply (k : SymKey) (v : V) : symMap k v = turn k.1 (v 0) (symSign k.2.1*v 1) (symSign k.2.2*v 2) := rfl

end
end T20
