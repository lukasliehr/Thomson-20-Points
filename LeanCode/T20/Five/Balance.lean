import T20.Five.Terms
import T20.GeometryDummyBudget
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Five
open T20.Dummy hiding Certificate cls leg leg_one leg_pos cls_two symm
open T20.Valence
namespace Certificate
variable (D : Certificate) (X : Family)
def trace (i : I) := ∑ m : Fin D.zonal,∑ r : Fin 3,D.data.zcol (cls i) m r^2
def Z (i j : I) := ∑ m : Fin D.zonal,∑ r : Fin 3,D.data.zcol (cls i) m r*D.data.zcol (cls j) m r*
    (leg m).val (gram X i j)
theorem Z_symm (i j : I) : D.Z X i j=D.Z X j i := by simp only [Z,symm X i j,mul_comm]
theorem Z_diag (ha : Good X) (i : I) : D.Z X i i=D.trace i := by simp only [Z,gram_self ha,leg_one,mul_one,trace,sq]
theorem Z_pos (ha : Good X) : 0≤∑ i,∑ j,D.Z X i j := by
  unfold Z
  rw [rotate]
  apply sum_nonneg
  intro m _
  rw [rotate]
  exact sum_nonneg fun r _ => leg_pos m ha.2 (fun i=>D.data.zcol (cls i) m r)
theorem trace_sum : 2*pairs (fun i j=>(D.trace i+D.trace j)/40)=∑ i,D.trace i := by
  have h := split_sum (fun i j=>(D.trace i+D.trace j)/40) (fun i j=>by rw [add_comm])
  simp only [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  simp only [←mul_sum,Nat.cast_ofNat] at h
  linarith only [h]
theorem zone_pos (ha : Good X) : 0≤0+pairs (D.zpair X) := by
  have h := D.Z_pos X ha
  rw [split_sum _ (D.Z_symm X)] at h
  change 0 ≤ 0+pairs (fun i j=>D.Z X i j+(D.trace i+D.trace j)/40)
  rw [pairs_add]
  simp only [D.Z_diag X ha] at h
  linarith only [h,D.trace_sum]

private theorem marked_count :
    ∀ j : I,j≠0 →
    (∑ k : I, if ((0:I)≠k ∧ j≠k) ∧ cls k=0 then 1 else 0 : ℕ) =
      5 - if cls j=0 then 1 else 0 := by decide +kernel

set_option maxHeartbeats 800000 in
theorem pole_balance (j : I) (hj : j≠0) (z x : ℝ) :
    (∑ k:I, if ((0:I)≠k ∧ j≠k) then (z-coeff (cls j) (cls k)*x)/19 else 0) = z := by
  let m := 5 - (if cls j=0 then 1 else 0 : ℝ)
  have count : (∑ k:I, if ((0:I)≠k ∧ j≠k) ∧ cls k=0 then 1 else 0 : ℝ)=m := by
    have h := congrArg (fun n:ℕ => (n:ℝ)) (marked_count j hj)
    have hn : (if cls j=0 then 1 else 0 : ℕ)≤5 := by split <;> decide
    simpa only [m,Nat.cast_sum,Nat.cast_sub hn,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using h
  have eq (k : I) : (if (0:I)≠k ∧ j≠k then (z-coeff (cls j) (cls k)*x)/19 else 0) =
      (if (0:I)≠k ∧ j≠k then (z+m*x)/19 else 0) -
      (if ((0:I)≠k ∧ j≠k) ∧ cls k=0 then 1 else 0)*x := by
    by_cases h : (0:I)≠k ∧ j≠k
    · rw [if_pos h,if_pos h]
      by_cases p : cls k=0
      · rw [if_pos (And.intro h p),coeff,if_pos p];unfold m;ring
      · rw [if_neg (fun r => p r.2),coeff,if_neg p];unfold m;ring
    · simp only [h,false_and,if_false,zero_mul,sub_zero]
  simp only [eq,sum_sub_distrib,← sum_mul,available_count hj.symm,count]
  ring

theorem share_total {i j : I} (hij : i<j) :
    shareSum (D.distributed X) i j=D.base X i j-D.zpair X i j := by
  have hj : j≠0 := ne_of_gt ((Fin.zero_le _).trans_lt hij)
  by_cases hi : i=0
  · subst i
    simp only [shareSum,distributed,share,cls_two,if_pos rfl,ite_true,ite_false,base,zpair]
    exact pole_balance j hj _ _
  · simp only [shareSum,distributed,share,cls_two,if_neg hi,ite_true,ite_false]
    rw [among _ _ hij.ne hi hj]
    unfold base zpair
    ring

def groupCount (s : Case) : ℕ := ![10,75,105,1140] s
def tagCase (i j k : I) := cas (cls i) (cls j) (cls k)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem group_counts : ∀ s : Case, (∑ i:I, ∑ j:I, ∑ k:I,
    if (i<j ∧ j<k) ∧ tagCase i j k=s then 1 else 0 : ℕ)=groupCount s := by decide +kernel

def rewardTotal (D : Certificate) : ℝ := ∑ s:Case,(groupCount s:ℝ)*(D.reward s:ℝ)
theorem income : triples D.bound = D.rewardTotal := by
  have split (i j k : I) : (if i<j ∧ j<k then D.bound i j k else 0) =
      ∑ s:Case,(if (i<j ∧ j<k) ∧ tagCase i j k=s then 1 else 0 : ℝ)*(D.reward s:ℝ) := by
    by_cases h : i<j ∧ j<k
    · simp [h,bound,constant,tagCase,ite_mul]
    · simp [h]
  simp only [triples,split]
  have rot (f : I→I→I→Case→ℝ) :
      (∑ i,∑ j,∑ k,∑ t,f i j k t)=∑ t,∑ i,∑ j,∑ k,f i j k t :=
    (sum_congr rfl fun i _ => rotate (f i)).trans sum_comm
  rw [rot]
  unfold rewardTotal
  refine sum_congr rfl fun s _ => ?_
  simp only [←sum_mul]
  congr 1
  exact_mod_cast group_counts s
#print axioms share_total
#print axioms income
end Certificate
end T20.Five
