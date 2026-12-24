import T20.SpokeAccount
open Finset
namespace T20.Spoke
open CaseGeometry
noncomputable section
variable {Y : Config} {d : ℕ} {q : ℝ}

def unitCredit (d : ℕ) (γ μ : ℝ) := (γ*d+μ*6.2832)/(Nat.choose d 2:ℝ)
def score (T : FanTrial Y d q) (γ μ : ℝ) (j k : T.selected) :=
  unitCredit d γ μ -
    (if T.next j=k then γ+μ*spokeAngle Y T.pole j.val k.val else 0) -
    (if T.next k=j then γ+μ*spokeAngle Y T.pole k.val j.val else 0)
def cost (T : FanTrial Y d q) (γ μ : ℝ) (j k : Fin 20) :=
  if hj : j∈T.selected then if hk : k∈T.selected then
    if j=k then 0 else score T γ μ ⟨j,hj⟩ ⟨k,hk⟩
  else 0 else 0

theorem cost_symm (T : FanTrial Y d q) (γ μ : ℝ) (j k : Fin 20) :
    cost T γ μ j k = cost T γ μ k j := by
  by_cases hj : j∈T.selected <;> by_cases hk : k∈T.selected <;>
    simp only [cost,hj,hk,↓reduceDIte,score,eq_comm (a:=j) (b:=k)]
  split <;> ring

theorem all_cost (T : FanTrial Y d q) (γ μ : ℝ) (mu : 0≤μ) (sz : 2≤d) :
    0 ≤ ∑ j,∑ k,cost T γ μ j k := by
  let S := T.selected
  let val (j : S) := γ+μ*spokeAngle Y T.pole j.val (T.next j).val
  have price (j k : S) : cost T γ μ j.val k.val =
      (if j=k then 0 else unitCredit d γ μ) -
      (if T.next j=k then val j else 0) - (if T.next k=j then val k else 0) := by
    have hj : j.val∈T.selected := j.property
    have hk : k.val∈T.selected := k.property
    simp only [cost,dif_pos hj,dif_pos hk,Subtype.coe_eta,Subtype.val_inj,score]
    by_cases eq : j=k
    · subst k; simp [T.fresh]
    rw [if_neg eq,if_neg eq]
    by_cases l : T.next j=k <;> by_cases r : T.next k=j <;>
      simp only [l,r,if_true,if_false,val,↓reduceIte]
  have restrict : (∑ j,∑ k,cost T γ μ j k)=∑ j : S,∑ k : S,cost T γ μ j.val k.val := by
    rw [←sum_subset (subset_univ S) (f:=fun j => ∑ k,cost T γ μ j k) (by intro x _ h; simp [cost,show x∉T.selected from h])]
    rw [←sum_coe_sort S]
    apply sum_congr rfl; intro j _
    rw [sum_coe_sort]
    symm
    exact sum_subset (subset_univ S) (by intro k _ h; simp [cost,show k∉T.selected from h])
  have count : (Fintype.card ↥S:ℝ)=d := by rw [Fintype.card_coe,T.size]
  have sumbase (j : S) :
      (∑ k : S, if j=k then (0:ℝ) else unitCredit d γ μ)=((d:ℝ)-1)*unitCredit d γ μ := by
    have eq (k : S) : (if j=k then (0:ℝ) else unitCredit d γ μ)=unitCredit d γ μ-
        (if j=k then unitCredit d γ μ else 0) := by split <;> ring
    rw [sum_congr rfl (fun k _ => eq k)]
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq,mem_univ,if_true,count];ring
  have left (j : S) : (∑ k : S,if T.next j=k then val j else 0) = val j := by simp
  have right : (∑ j : S,∑ k : S,if T.next k=j then val k else 0)=∑ k : S,val k := by
    rw [sum_comm];simp only [left]
  have ang : (∑ k : S,val k) ≤ γ*d+μ*6.2832 := by
    have bound := T.angleSum.trans (by linarith only [Real.pi_lt_d20] : 2*Real.pi≤6.2832)
    simp only [val,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,count,←mul_sum]
    linarith only [mul_le_mul_of_nonneg_left bound mu]
  have w : (d:ℝ)*((d:ℝ)-1) = 2*(Nat.choose d 2:ℝ) := by
    have eq : d*(d-1)=2*Nat.choose d 2 := by
      have h := Nat.add_one_mul_choose_eq (d-1) 1
      rw [Nat.sub_add_cancel (show 1≤d by omega),Nat.choose_one_right] at h
      simpa [mul_comm] using h
    have cast := congrArg (fun x : ℕ => (x:ℝ)) eq
    push_cast [Nat.cast_sub (show 1≤d by omega)] at cast
    exact cast
  have cn : 0<(Nat.choose d 2:ℝ) := by exact_mod_cast Nat.choose_pos sz
  have offset : (d:ℝ)*(((d:ℝ)-1)*unitCredit d γ μ) = 2*(γ*d+μ*6.2832) := by
    rw [←mul_assoc,w,unitCredit];field_simp
  rw [restrict]
  simp only [price,sum_sub_distrib,sumbase,left,right,sum_const,card_univ,nsmul_eq_mul,count,offset]
  linarith only [ang]
#print axioms all_cost
end
end T20.Spoke
