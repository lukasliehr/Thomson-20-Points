import T20.PairBernInputs
import T20.HarmonicPrice
import Mathlib.Tactic

namespace T20.Pair.Geometry
open Finset
open scoped RealInnerProductSpace
variable {x y z : V}

theorem projection_floor {p q : ℝ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hp : 0 ≤ p)
    (hq : 0 < q) (hlo : p ≤ inner ℝ (x+y) z) (hhi : ‖z‖^2 ≤ q) :
    p^2/(2*q)-1 ≤ inner ℝ x y := by
  have low := hlo.trans (real_inner_le_norm (x+y) z)
  have low2 := mul_self_le_mul_self hp low
  have high2 := mul_le_mul_of_nonneg_left hhi (sq_nonneg ‖x+y‖)
  have h : p^2 ≤ ‖x+y‖^2*q := by nlinarith only [low2,high2]
  rw [norm_add_sq_real,hx,hy] at h
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [h]

theorem common_norm {m : ℕ} (Z : Fin m → V) (hz : ∀ i, ‖Z i‖=1)
    (hb : ∀ i j, i ≠ j → inner ℝ (Z i) (Z j) ≤ 389/500) :
    ‖∑ i, Z i‖^2 ≤ (m:ℝ)*(1+(m-1)*(389/500)) := by
  have row (i j : Fin m) : inner ℝ (Z i) (Z j) ≤ (if j=i then 1-389/500 else 0) + 389/500 := by
    by_cases he : j=i
    · subst j; rw [real_inner_self_eq_norm_sq,hz]; norm_num
    · simpa [he] using hb i j (Ne.symm he)
  rw [← real_inner_self_eq_norm_sq]
  rw [sum_inner]
  simp only [inner_sum]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, ((if j=i then 1-389/500 else 0) + 389/500 : ℝ) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => row i j
    _ = (m:ℝ)*(1+(m-1)*(389/500)) := by simp [sum_add_distrib]; ring

theorem common_floor {m : ℕ} (hm : 0 < m) (Z : Fin m → V) (hz : ∀ i, ‖Z i‖=1)
    (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hb : ∀ i j, i ≠ j → inner ℝ (Z i) (Z j) ≤ 389/500)
    (hlo : ∀ i, 5921/20000 ≤ inner ℝ x (Z i) ∧ 5921/20000 ≤ inner ℝ y (Z i)) :
    2*m*(5921/20000:ℝ)^2/(1+(m-1)*(389/500))-1 ≤ inner ℝ x y := by
  have pos : (1:ℝ) ≤ m := by exact_mod_cast hm
  have den : 0 < 1+((m:ℝ)-1)*(389/500) := by linarith
  have low : (m:ℝ)*(2*(5921/20000)) ≤ inner ℝ (x+y) (∑ i,Z i) := by
    rw [inner_sum]
    simpa using (sum_le_sum (s:=univ) (fun (i : Fin m) _ => show 2*(5921/20000:ℝ) ≤ inner ℝ (x+y) (Z i) by rw [inner_add_left]; linarith [(hlo i).1,(hlo i).2]))
  have step := projection_floor hx hy (show 0 ≤ (m:ℝ)*(2*(5921/20000)) by positivity)
    (show 0 < (m:ℝ)*(1+(m-1)*(389/500)) by positivity) low (common_norm Z hz hb)
  convert step using 1; field_simp [den, show (m:ℝ) ≠ 0 by linarith]
theorem common_slot {m : ℕ} (hm : 0 < m) (hm4 : m ≤ 4) (Z : Fin m → V)
    (hz : ∀ i, ‖Z i‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hb : ∀ i j, i ≠ j → inner ℝ (Z i) (Z j) ≤ 389/500)
    (hlo : ∀ i, 5921/20000 ≤ inner ℝ x (Z i) ∧ 5921/20000 ≤ inner ℝ y (Z i)) :
    ((Bern.productBand (1+m)).1:ℝ) ≤ inner ℝ x y := by
  have floor := common_floor hm Z hz hx hy hb hlo
  have eq : ∀ j : Fin 4, (Bern.productBand (1+(j.val+1))).1 =
      2*(j.val+1:ℕ)*(5921/20000:ℚ)^2/(1+(((j.val+1:ℕ):ℚ)-1)*(389/500))-1 := by decide +kernel
  have here := eq ⟨m-1,by omega⟩
  dsimp only at here
  rw [show m-1+1=m by omega] at here
  rw [here]; push_cast; exact floor

theorem opposite_floor {a b : V} (hx : ‖x‖=1) (hy : ‖y‖=1) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (edge : inner ℝ a b ≤ 389/500)
    (left : 5921/20000 + 425/1000 ≤ inner ℝ x a + inner ℝ x b)
    (right : 5921/20000 + 425/1000 ≤ inner ℝ y a + inner ℝ y b) :
    -177/250 < inner ℝ x y := by
  have low : 2*(5921/20000 + 425/1000) ≤ inner ℝ (x+y) (a+b) := by
    rw [inner_add_left,inner_add_right,inner_add_right]; linarith
  have high : ‖a+b‖^2 ≤ 2+2*(389/500) := by rw [norm_add_sq_real,ha,hb]; linarith
  exact lt_of_lt_of_le (by norm_num) (projection_floor hx hy (by norm_num) (by norm_num) low high)

#print axioms common_slot
#print axioms opposite_floor
end T20.Pair.Geometry
