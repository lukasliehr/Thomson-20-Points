import T20.GeometryDummyTerms

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Dummy
open Valence
theorem cls_two {i : I} : cls i=2 ↔ i=0 := by by_cases e : i=0 <;> simp [cls,e]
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
    simp only [base,basic,cls,hi,hj,if_false,show (1:Cl) ≠ 2 by decide,or_false,pairEnergy]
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
end Certificate
end T20.Dummy
