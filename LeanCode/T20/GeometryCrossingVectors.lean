import T20.GeometryDiagonal
import T20.SepHarmonicBase

/-! Short arcs as rays through convex combinations of endpoints. -/
open scoped RealInnerProductSpace
noncomputable section
namespace T20.GeometryDiagonal

def blend (x y : V) (a : ℝ) : V := ((1+a)/2) • x + ((1-a)/2) • y

def crossAt (x y z w : V) (a b : ℝ) : Prop :=
  ‖blend z w b‖ • blend x y a = ‖blend x y a‖ • blend z w b

theorem blend_len {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (a : ℝ) :
    ‖blend x y a‖^2 = (1 + ⟪x,y⟫)/2 + (1-(1+⟪x,y⟫)/2)*a^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [blend,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y, real_inner_comm x y, hx, hy]
  ring

theorem blend_dot (x y z w : V) (a b : ℝ) :
    4 * ⟪blend x y a, blend z w b⟫ =
      (1+a)*(1+b)*⟪x,z⟫ + (1+a)*(1-b)*⟪x,w⟫ +
      (1-a)*(1+b)*⟪y,z⟫ + (1-a)*(1-b)*⟪y,w⟫ := by
  simp only [blend,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem blend_cap {x z w : V} {b : ℝ} (hb : |b| ≤ 1)
    (hxz : ⟪x,z⟫ ≤ 0.778) (hxw : ⟪x,w⟫ ≤ 0.778) :
    ⟪x,blend z w b⟫ ≤ 0.778 := by
  simp only [blend, inner_add_right, real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left hxz (show 0 ≤ 1+b by linarith [(abs_le.mp hb).1]),
    mul_le_mul_of_nonneg_left hxw (sub_nonneg.mpr (abs_le.mp hb).2)]

theorem blends_cap {x y z w : V} {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hxz : ⟪x,z⟫ ≤ 0.778) (hxw : ⟪x,w⟫ ≤ 0.778)
    (hyz : ⟪y,z⟫ ≤ 0.778) (hyw : ⟪y,w⟫ ≤ 0.778) :
    ⟪blend x y a, blend z w b⟫ ≤ 0.778 :=
  (real_inner_comm _ _).trans_le (blend_cap ha
    ((real_inner_comm _ _).trans_le (blend_cap hb hxz hxw))
    ((real_inner_comm _ _).trans_le (blend_cap hb hyz hyw)))

theorem cross_product {x y z w : V} {a b : ℝ} (hc : crossAt x y z w a b)
    (hp : 0 < ‖blend z w b‖) : ⟪blend x y a, blend z w b⟫ = ‖blend x y a‖ * ‖blend z w b‖ := by
  have he := congrArg (fun v : V => ⟪v,blend z w b⟫) hc
  rw [real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at he
  exact mul_left_cancel₀ hp.ne' (by linarith only [he])

theorem end_cap {x y z w p : V} {a b : ℝ} (hc : crossAt x y z w a b) (hb : |b| ≤ 1)
    (hpz : ⟪p,z⟫ ≤ 0.778) (hpw : ⟪p,w⟫ ≤ 0.778) :
    ‖blend z w b‖ * ⟪p, blend x y a⟫ ≤ 0.778 * ‖blend x y a‖ := by
  have he := congrArg (fun v : V => ⟪p,v⟫) hc
  rw [real_inner_smul_right,real_inner_smul_right] at he
  exact he.trans_le ((mul_le_mul_of_nonneg_left (blend_cap hb hpz hpw)
    (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem heavy_cap {x y z w : V} {a b : ℝ} (hc : crossAt x y z w a b)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hb : |b| ≤ 1)
    (hxz : ⟪x,z⟫ ≤ 0.778) (hxw : ⟪x,w⟫ ≤ 0.778)
    (hyz : ⟪y,z⟫ ≤ 0.778) (hyw : ⟪y,w⟫ ≤ 0.778) :
    ‖blend z w b‖ * ((1+⟪x,y⟫)/2 + (1-(1+⟪x,y⟫)/2) * |a|) ≤ 0.778 * ‖blend x y a‖ := by
  rcases le_total 0 a with ha|ha
  · have he := end_cap hc hb hxz hxw
    simp only [blend, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq x,
      hx, abs_of_nonneg ha] at he ⊢
    linarith only [he]
  · have he := end_cap hc hb hyz hyw
    simp only [blend, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq y,
      hy, real_inner_comm x y, abs_of_nonpos ha] at he ⊢
    linarith only [he]

end T20.GeometryDiagonal
