import T20.PairGeometry
import T20.CaseGeometry
import Mathlib.Tactic
namespace T20.Rank.Geometry
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

/-- Lower bound from any selected common neighbours and their individual
edge floors. The caller may use a prefix of the neighbours sorted by score. -/
theorem common_scores {x y : V} {m : Nat} (hm : 0 < m) (Z : Fin m → V) (score : Fin m → ℝ)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ∀ i, ‖Z i‖=1) (cap : ∀ i j, i≠j → inner ℝ (Z i) (Z j) ≤ 389/500)
    (nonneg : 0 ≤ ∑ i,score i) (hscore : ∀ i, score i ≤ inner ℝ x (Z i)+inner ℝ y (Z i)) :
    (∑ i,score i)^2/(2*((m:ℝ)*(1+(m-1)*(389/500))))-1 ≤ inner ℝ x y := by
  have one : (1:ℝ)≤m := by exact_mod_cast hm
  have den : 0 < 1+((m:ℝ)-1)*(389/500) := by linarith
  have low : (∑ i,score i) ≤ inner ℝ (x+y) (∑ i,Z i) := by
    rw [inner_sum]; exact sum_le_sum fun i _ => by rw [inner_add_left]; exact hscore i
  exact Pair.Geometry.projection_floor hx hy nonneg (by positivity) low (Pair.Geometry.common_norm Z hz cap)

private theorem orth (n x y : V) {s : ℝ} (hn : ‖n‖=1) (hx : inner ℝ n x=s) (hy : inner ℝ n y=s) :
    inner ℝ (x-s • n) (y-s • n) = inner ℝ x y-s^2 := by
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm n x,hx,hy,real_inner_self_eq_norm_sq,hn]; ring

/-- A supporting plane through a triangle controls the projection of the
third vertex against the sum of the endpoints of the opposite edge. -/
theorem support_sum {x y z n : V} {s P H : ℝ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) (hn : ‖n‖=1)
    (hs : H ≤ s^2) (ex : inner ℝ n x=s) (ey : inner ℝ n y=s) (ez : inner ℝ n z=s)
    (edge : (1+inner ℝ x y)/2 ≤ P) :
    2*(H-Real.sqrt ((P-H)*(1-H))) ≤ inner ℝ z x+inner ℝ z y := by
  let v := (1/2:ℝ) • (x+y)
  have ev : inner ℝ n v=s := by dsimp [v]; rw [real_inner_smul_right,inner_add_right,ex,ey]; ring
  have nv : ‖v‖^2 ≤ P := by
    dsimp [v]; rw [norm_smul,mul_pow,norm_add_sq_real,hx,hy,Real.norm_eq_abs]; norm_num at edge ⊢; linarith
  have sz : ‖z-s • n‖^2=1-s^2 := by rw [← real_inner_self_eq_norm_sq,orth n z z hn ez ez,real_inner_self_eq_norm_sq,hz]; ring
  have sv : ‖v-s • n‖^2=‖v‖^2-s^2 := by rw [← real_inner_self_eq_norm_sq,orth n v v hn ev ev,real_inner_self_eq_norm_sq]
  have gz : 0 ≤ 1-H := by linarith only [sq_nonneg ‖z-s • n‖,sz,hs]
  have gv : 0 ≤ P-H := by linarith only [sq_nonneg ‖v-s • n‖,sv,nv,hs]
  have sq : (‖v-s • n‖*‖z-s • n‖)^2 ≤ (P-H)*(1-H) := by
    rw [mul_pow]
    exact mul_le_mul (by linarith only [sv,nv,hs]) (by linarith only [sz,hs]) (sq_nonneg _) gv
  have root : ‖v-s • n‖*‖z-s • n‖ ≤ Real.sqrt ((P-H)*(1-H)) := le_of_sq_le_sq (by rw [Real.sq_sqrt (mul_nonneg gv gz)]; exact sq) (Real.sqrt_nonneg _)
  have lr := (abs_le.mp (abs_real_inner_le_norm (z-s • n) (v-s • n))).1
  rw [orth n z v hn ez ev] at lr
  have pr : inner ℝ z v=(1/2)*(inner ℝ z x+inner ℝ z y) := by dsimp [v]; rw [real_inner_smul_right,inner_add_right]
  rw [pr] at lr
  linarith only [lr,hs,root,mul_comm ‖z-s • n‖ ‖v-s • n‖]
#print axioms support_sum
#print axioms common_scores
end
end T20.Rank.Geometry
