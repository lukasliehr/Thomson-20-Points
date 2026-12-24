import T20.Five.Model
import T20.GeometryDummyTerms
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Five
open T20.Dummy hiding Certificate cls leg leg_one leg_pos
open Valence

theorem Certificate.Valid.height {D : Certificate} (h : D.Valid) : 0.778≤D.h ∧ D.h<1 := by
  rw [h.top];constructor <;> norm_num
namespace Certificate
variable (D : Certificate) (X : Family)
def domain := ∀ i j, i≠j → gram X i j ≤ if i=0 ∨ j=0 then D.h else 0.778
theorem domain_extend {Y : Config} {n : V} (hp : ∀j,⟪n,Y j⟫≤D.h)
    (hcap : ∀i j,i≠j → Separation.gram Y i j≤0.778) : D.domain (extend Y n) := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hij rfl).elim
  · simpa [extend,gram] using hp _
  · simpa [extend,gram,real_inner_comm (Y _) n] using hp _
  · simpa [extend,gram,Separation.gram] using hcap _ _ (fun h=>hij (congrArg Fin.succ h))

theorem weight_bound (p : List ℤ) {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) D.h) (hh : 0.778≤D.h) :
    |Valence.scaled p (Valence.arg t)| ≤ D.extendedNorm p := by
  have hZ : Valence.arg t ∈ Set.Icc (-1:ℝ) (Valence.arg D.h) := by
    unfold Valence.arg; constructor <;> linarith [ht.1,ht.2]
  have hTop : 1≤Valence.arg D.h := by unfold Valence.arg; linarith
  simp only [Valence.scaled,Curves.seriesR,extendedNorm,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^48)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2^48)).mpr
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_left (GeometryChebOuter.extended k.val hTop hZ)
    (abs_nonneg (((p.getD k.val 0):ℤ):ℝ))
  linarith only [h]

def roots : Roots where
  count := D.orders
  rank := D.ranks
  amp i m r j := if i=j then 0 else D.data.amp (cls i) (cls j) m r (gram X i j)
def weights (i j : I) := -D.data.weight (cls i) (cls j) (gram X i j)
def corrected := (D.roots X).S X-mixedForce X (D.weights X)
def base (i j : I) := D.basic (cls i) (cls j) (gram X i j)
def distributed (i j k : I) := D.share (cls i) (cls j) (cls k) (gram X i j)
def zpair (i j : I) := D.zone (cls i) (cls j) (gram X i j)
def bound (i j k : I) := D.constant (cls i) (cls j) (cls k)

theorem S_eq {i j k : I} (h : i≠j) (g : i≠k) :
    (D.roots X).S X i j k = D.angular (cls i) (cls j) (cls k) (gram X i j) (gram X i k) (gram X j k) := by
  simp only [roots,Roots.S,if_neg h,if_neg g,angular]
  rfl
theorem zero : rootConst (D.corrected X)=0 := by
  simp [rootConst,corrected,Roots.S,roots,mixedForce]

end Certificate
theorem cls_two {i : I} : cls i=2 ↔ i=0 := by unfold cls;split_ifs <;> simp_all
theorem symm (X : Family) (i j : I) : gram X i j=gram X j i := real_inner_comm _ _
namespace Certificate
variable (D : Certificate) (X : Family)
theorem pair_eq (ha : Good X) {i j : I} (h : i≠j) :
    rootPair (D.corrected X) i j =
      D.angular (cls i) (cls j) (cls j) (gram X i j) (gram X i j) 1+
      D.angular (cls j) (cls i) (cls i) (gram X i j) (gram X i j) 1+
      (if i=0 ∨ j=0 then 0 else (D.data.weight (cls i) (cls j) (gram X i j)+
        D.data.weight (cls j) (cls i) (gram X i j))*(1+gram X i j)*‖X i-X j‖⁻¹/2) := by
  have e (a b : I) : (D.roots X).S X a a b=0 := by simp [Roots.S,roots]
  have f (a b : I) : (D.roots X).S X a b a=0 := by simp [Roots.S,roots]
  have g (a b : I) : mixedForce X (D.weights X) a a b=0 := by simp [mixedForce]
  simp only [rootPair,corrected,Pi.sub_apply,e,f,g,origin_force,diagonal_force ha _ h,diagonal_force ha _ h.symm,
    D.S_eq X h h,D.S_eq X h.symm h.symm,gram_self ha,symm X j i,norm_sub_rev (X j) (X i),weights]
  by_cases hp : i=0 ∨ j=0
  · simp [hp,show j=0 ∨ i=0 from or_comm.mp hp]
  · obtain ⟨hi,hj⟩ := not_or.mp hp
    simp [hi,hj] <;> ring

theorem radial_le (hv : D.Valid) (ha : Good X) (hd : D.domain X) {i j : I} (hne : i<j) :
    D.base X i j+rootPair (D.corrected X) i j ≤ pairEnergy X i j := by
  rw [D.pair_eq X ha hne.ne]
  by_cases hc : i=0 ∨ j=0
  · simp only [base,basic,cls_two,hc,if_true,pairEnergy]
    linarith
  · obtain ⟨hi,hj⟩ := not_or.mp hc
    have cap := hd i j hne.ne
    simp only [hc,if_false] at cap
    have h := hv.radial _ ⟨lower ha i j,cap⟩
    rw [chord ha] at h
    simp only [base,basic,cls_two,hi,hj,if_false,or_false,pairEnergy,Valence.Data.weight,Valence.Data.directed]
    simp only [Valence.Data.weight,Valence.Data.directed,show (1:Cl) ≠ 2 by decide,if_false] at h
    linarith only [h]

theorem approx_term (hv : D.Valid) (ha : Good X) (hd : D.domain X) {i j k : I}
    (h : i≠j) (g : i≠k) : D.corrected X i j k ≤
      D.term (cls i) (cls j) (cls k) (gram X i j) (gram X i k) (gram X j k) := by
  simp only [corrected,Pi.sub_apply,D.S_eq X h g,Certificate.term,Certificate.force,cls_two,mixedForce,
    weights,forceTerm,real_inner_smul_right,inner_sub_right,real_inner_comm (X i) (X j)]
  by_cases e : i=0 ∨ k=0
  · simp [e,or_assoc,or_left_comm,h]
  · obtain ⟨hi,hk⟩ := not_or.mp e
    have htk := hd i k g
    simp only [e,if_false] at htk
    have q := hv.inv _ ⟨lower ha i k,htk⟩
    rw [chord ha] at q
    have w : |D.data.weight (cls i) (cls j) (gram X i j)| ≤ D.absWeight (cls i) (cls j) := by
      by_cases ej : j=0
      · have hx := hd i j h
        simp only [hi,ej,or_true,if_true] at hx
        rw [absWeight,if_pos (cls_two.mpr ej)]
        exact D.weight_bound _ ⟨lower ha i j,by simpa [ej] using hx⟩ hv.height.1
      · have hx := hd i j h
        simp only [hi,ej,or_false,if_false] at hx
        rw [absWeight,if_neg (fun p => ej (cls_two.mp p))]
        exact Valence.scaled_bound _ (Valence.arg_abs ⟨lower ha i j,hx⟩)
    have est := Valence.estimate (mixed_abs ha i j k) w q
    simp only [hi,hk,h,or_false,if_false,neg_mul,sub_neg_eq_add]
    unfold gram at est ⊢
    linarith only [est]
#print axioms approx_term
end Certificate
end T20.Five
