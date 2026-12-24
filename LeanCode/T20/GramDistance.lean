import T20.RootProducts
import T20.FrameModel
import T20.CandidateStationary

namespace T20.Local
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace

abbrev GramSpace := EuclideanSpace ℝ (Fin 20 × Fin 20)
def gramVector (Y : Config) : GramSpace :=
  WithLp.toLp 2 (fun a : Fin 20 × Fin 20 => if a.1<a.2 then inner ℝ (Y a.1) (Y a.2) else 0)
def gramDistance (Y X : Config) : ℝ := ‖gramVector Y - gramVector X‖

theorem gram_sq (Y X : Config) :
    (gramDistance Y X)^2 = ∑ i : Fin 20, ∑ j : Fin 20, if i<j then (inner ℝ (Y i) (Y j)-inner ℝ (X i) (X j))^2 else 0 := by
  unfold gramDistance
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i<j <;> simp [gramVector,h,PiLp.sub_apply]

theorem coordinate_gap (Y X : Config) {i j : Fin 20} (h : i<j) :
    |inner ℝ (Y i) (Y j)-inner ℝ (X i) (X j)| ≤ gramDistance Y X := by
  have hnon (k l : Fin 20) : 0 ≤ (if k<l then (inner ℝ (Y k) (Y l)-inner ℝ (X k) (X l))^2 else 0) := by split <;> positivity
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change |_ - _|^2 ≤ (gramDistance Y X)^2
  rw [sq_abs,gram_sq]
  calc
    _ = (if i<j then (inner ℝ (Y i) (Y j)-inner ℝ (X i) (X j))^2 else 0) := (if_pos h).symm
    _ ≤ ∑ l, if i<l then (inner ℝ (Y i) (Y l)-inner ℝ (X i) (X l))^2 else 0 :=
      single_le_sum (fun l _ => hnon i l) (mem_univ j)
    _ ≤ _ := single_le_sum (fun k _ => sum_nonneg (fun l _ => hnon k l)) (mem_univ i)

theorem full_gram_sq (Y X : Config) (hy : admissible Y) (hx : admissible X) :
    (∑ i, ∑ j, (inner ℝ (Y i) (Y j)-inner ℝ (X i) (X j))^2) = 2*(gramDistance Y X)^2 := by
  let f := fun i j => (inner ℝ (Y i) (Y j)-inner ℝ (X i) (X j))^2
  have diag (i) : f i i=0 := by simp [f,real_inner_self_eq_norm_sq,hx.2,hy.2]
  have sym (i j) : f j i=f i j := by simp only [f,real_inner_comm (Y j) (Y i),real_inner_comm (X j) (X i)]
  rw [gram_sq]
  change (∑ i,∑ j,f i j)=2*∑ i,∑ j,if i < j then f i j else 0
  rw [sum_diag_cross univ f]
  simp only [diag,sum_const_zero,zero_add,mul_sum,mul_ite,mul_zero]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : i < j <;> simp [h,two_mul,sym i j]

theorem reference_gap (p : Fin 3 → ℝ) (near : ∀ i, |p i - Numeric.seed i| ≤ 1/(10:ℝ)^104) :
    gramDistance (conf p) Numeric.referenceConfig < 0.000002 := by
  have h (i j : Fin 20) : (if i<j then (inner ℝ (conf p i) (conf p j)-inner ℝ (Numeric.referenceConfig i) (Numeric.referenceConfig j))^2 else 0)
       ≤ (1/(10:ℝ)^101)^2 := by
    by_cases h : i<j
    · rw [if_pos h,← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (Numeric.product_at_root near i j h).1
    · simp [h]
  have hs := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => h i j))
  rw [←gram_sq] at hs
  have bound : (gramDistance (conf p) Numeric.referenceConfig)^2 ≤ 400*(1/(10:ℝ)^101)^2 := by
    calc
      _ ≤ _ := hs
      _ = _ := by norm_num
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
  exact bound.trans_lt (by norm_num)

theorem distance_to_candidate (Y : Config) (p : Fin 3 → ℝ) (near : ∀ i, |p i - Numeric.seed i| ≤ 1/(10:ℝ)^104)
    (hY : gramDistance Y Numeric.referenceConfig ≤ 0.005658) : gramDistance Y (conf p) < 0.00566 := by
  have triangle := dist_triangle (gramVector Y) (gramVector Numeric.referenceConfig) (gramVector (conf p))
  simp only [dist_eq_norm] at triangle
  rw [norm_sub_rev (gramVector Numeric.referenceConfig) (gramVector (conf p))] at triangle
  change gramDistance Y (conf p) ≤ gramDistance Y Numeric.referenceConfig + gramDistance (conf p) Numeric.referenceConfig at triangle
  linarith [reference_gap p near]
#print axioms distance_to_candidate
end
end T20.Local
