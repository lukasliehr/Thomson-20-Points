import T20.GeometryDummyBounds
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Dummy
open T20.Valence
theorem split_term (f : I → I → ℝ) (hs : ∀ i j, f i j = f j i) (i j : I) :
    f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0)
      + (if j < i then f j i else 0) :=
  (lt_trichotomy i j).elim
    (fun hij => by simp [hij, hij.ne, not_lt.mpr hij.le])
    (Or.rec (fun hij => by simp [hij]) fun hji =>
      by simp [hji, hji.ne', not_lt.mpr hji.le, hs i j])

theorem split_sum (f : I → I → ℝ) (hs : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = (∑ i, f i i) + 2 * pairs f :=
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i j else 0) + (if i < j then f i j else 0)
      + (if j < i then f j i else 0)) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => split_term f hs i j
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, pairs, two_mul]
      rw [add_assoc, sum_comm (f := fun i j : I => if j < i then f j i else 0)]


theorem available_count {i j : I} (h : i≠j) (z : ℝ) :
    (∑ k : I,if i≠k ∧ j≠k then z else 0)=19*z := by
  rw [←sum_filter]
  have e : univ.filter (fun k:I => i≠k ∧ j≠k)=(univ.erase i).erase j := by ext; simp [eq_comm,and_comm]
  rw [e,sum_const,nsmul_eq_mul]
  simp [card_erase_of_mem,Ne.symm h]

theorem among (a b : ℝ) {i j : I} (h : i ≠ j) (h₁ : i ≠ 0) (h₂ : j ≠ 0) :
    (∑ k : I, if i ≠ k ∧ j ≠ k then if k = 0 then a else b else 0) = a + 18*b := by
  have he (k : I) : (if i ≠ k ∧ j ≠ k then if k = 0 then a else b else 0) =
      (if i ≠ k ∧ j ≠ k then b else 0) + if k=0 then a-b else 0 := by
    by_cases e : k = 0 <;> simp [e,h₁,h₂]
  simp only [he, sum_add_distrib, available_count h, sum_ite_eq', mem_univ, if_true]
  ring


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
theorem share_total {i j : I} (hij : i<j) :
    shareSum (D.distributed X) i j=D.base X i j-D.zpair X i j := by
  have hj : j≠0 := ne_of_gt ((Fin.zero_le _).trans_lt hij)
  by_cases hi : i=0
  · subst i
    simp only [shareSum,distributed,share,cls_two,if_pos rfl,ite_true,ite_false,base,zpair]
    rw [available_count (Ne.symm hj)]
    ring
  · simp only [shareSum,distributed,share,cls_two,if_neg hi,ite_true,ite_false]
    rw [among _ _ hij.ne hi hj]
    simp [base,zpair,cls,hi,hj]
    ring
theorem income : triples (D.bound)=190*(D.poleConstant:ℝ)+1140*(D.freeConstant:ℝ) := by
  have split (i j k : I) : (if i<j ∧ j<k then D.bound i j k else 0) =
    (if i=0 ∧ i<j ∧ j<k then 1 else 0)*(D.poleConstant:ℝ)+
    (if i≠0 ∧ i<j ∧ j<k then 1 else 0)*(D.freeConstant:ℝ) := by
    simp only [bound,constant,cls_two]
    split_ifs <;> simp_all
  have pol : (∑ i : I,∑ j : I,∑ k : I,if i=0 ∧ i<j ∧ j<k then 1 else 0 : ℕ)=190 := by decide +kernel
  have free : (∑ i : I,∑ j : I,∑ k : I,if i≠0 ∧ i<j ∧ j<k then 1 else 0 : ℕ)=1140 := by decide +kernel
  have hp : (∑ i : I,∑ j : I,∑ k : I,if i=0 ∧ i<j ∧ j<k then 1 else 0 : ℝ)=190 := by exact_mod_cast pol
  have hf : (∑ i : I,∑ j : I,∑ k : I,if i≠0 ∧ i<j ∧ j<k then 1 else 0 : ℝ)=1140 := by exact_mod_cast free
  simp only [triples,split,sum_add_distrib,←sum_mul,hp,hf]
theorem span {i j : I} (hv : D.Valid) (ha : Good X) (hd : D.domain X) (hij : i<j) :
    (D.data.spans (Valence.edge (cls i) (cls j))).contains (gram X i j) := by
  have e := hd i j hij.ne
  have l := lower ha i j
  have hj : j≠0 := ne_of_gt ((Fin.zero_le _).trans_lt hij)
  by_cases hi : i=0
  · simp only [hi,cls,if_pos rfl,if_neg hj,Valence.edge,ite_true,ite_false] at ⊢
    rw [hv.spans.1]
    simp only [hi,hj,true_or,if_true,h] at e
    simp only [hi] at l
    change ((-1000:ℤ):ℝ)≤1000*gram X 0 j ∧ 1000*gram X 0 j≤((D.height:ℤ):ℝ)
    push_cast
    exact ⟨by linarith only [l],by linarith only [e]⟩
  · simp only [cls,if_neg hi,if_neg hj,Valence.edge,show (1:Cl)≠2 by decide,ite_true,ite_false] at ⊢
    rw [hv.spans.2]
    simp only [hi,hj,or_false,if_false] at e
    change ((-1000:ℤ):ℝ)≤1000*gram X i j ∧ 1000*gram X i j≤(778:ℝ)
    push_cast
    exact ⟨by linarith only [l],by linarith only [e]⟩
theorem on_sorted (hv : D.Valid) (ha : Good X) (hd : D.domain X)
    {i j k : I} (hij : i<j) (hjk : j<k) :
    0≤D.slack (cls i) (cls j) (cls k) (gram X i j) (gram X i k) (gram X j k) := by
  have hj : j≠0 := ne_of_gt ((Fin.zero_le _).trans_lt hij)
  have hk : k≠0 := ne_of_gt ((Fin.zero_le _).trans_lt hjk)
  have h : D.Checked (cls i) (cls j) (cls k) := by
    by_cases hi : i=0
    · simpa [cls,hi,hj,hk] using hv.pair
    · simpa [cls,hi,hj,hk] using hv.ordinary
  exact h _ _ _ (ha.2 i) (ha.2 j) (ha.2 k) (D.span X hv ha hd hij) (D.span X hv ha hd (hij.trans hjk)) (D.span X hv ha hd hjk)
theorem mixed_bound (hv : D.Valid) (ha : Good X) (hd : D.domain X)
    {i j k : I} (h : i < j) (g : j < k) :
    rootMixed (D.corrected X) i j k ≤
      D.mixed (cls i) (cls j) (cls k) (gram X i j) (gram X i k) (gram X j k) := by
  have ht : ∀ i j k, i ≠ j → i ≠ k → D.corrected X i j k ≤
      D.term (cls i) (cls j) (cls k) (gram X i j) (gram X i k) (gram X j k) :=
    fun _ _ _ hi hj => D.approx_term X hv ha hd hi hj
  have hn := add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (ht i j k h.ne (h.trans g).ne) (ht i k j (h.trans g).ne h.ne))
      (ht j i k h.ne' g.ne)) (ht j k i g.ne h.ne'))
    (ht k i j (h.trans g).ne' g.ne')) (ht k j i g.ne' (h.trans g).ne')
  simpa only [rootMixed, mixed, show gram X j i = gram X i j from real_inner_comm _ _,
    show gram X k i = gram X i k from real_inner_comm _ _,
    show gram X k j = gram X j k from real_inner_comm _ _] using hn

theorem claim (hv : D.Valid) (ha : Good X) (hd : D.domain X)

    (i j k : I) (h : i < j) (g : j < k) :
    D.bound i j k + rootMixed (D.corrected X) i j k ≤
      shares (D.distributed X) i j k + 0 := by
  have hs := D.on_sorted X hv ha hd h g
  have hm := D.mixed_bound X hv ha hd h g
  unfold slack at hs
  change D.constant _ + _ ≤
    D.share (cls i) (cls j) (cls k) (gram X i j) +
    D.share (cls i) (cls k) (cls j) (gram X i k) +
    D.share (cls j) (cls k) (cls i) (gram X j k) + 0
  linarith only [hs,hm]

theorem bound_energy {Y : Config} (ha : admissible Y) (hs : stationary Y) {n : V} (hn : ‖n‖=1)
    (realCap : ∀i j,i≠j → Separation.gram Y i j≤0.778) (auxCap : ∀ i,⟪n,Y i⟫≤D.h)
    (hv : D.Valid) : 190*(D.poleConstant:ℝ)+1140*(D.freeConstant:ℝ) ≤ T20.energy Y := by
  let X := extend Y n
  have good := good_extend ha hn hv.height.2 auxCap
  have dom := D.domain_extend auxCap realCap
  have hp (i j : I) (h : i<j) : shareSum (D.distributed X) i j+rootPair (D.corrected X) i j+D.zpair X i j ≤ pairEnergy X i j+0+0 := by
    rw [D.share_total X h]
    linarith only [D.radial_le X hv good dom h]
  have H := account (Y:=X) (D.distributed X) (rootMixed (D.corrected X)) (D.bound) (fun _ _ _=>0)
    (rootPair (D.corrected X)) (D.zpair X) (fun _ _=>0) (fun _ _=>0) (rootConst (D.corrected X)) 0
    (corrected_pos ha hs n hn (D.roots X) (D.weights X)) (D.zone_pos X good) hp (D.claim X hv good dom)
  simpa only [D.income,D.zero,show pairs (fun _ _=>0)=0 by simp [pairs],show triples (fun _ _ _=>0)=0 by simp [triples],
    sub_zero,add_zero,X,energy_extend] using H
#print axioms bound_energy
end Certificate
end T20.Dummy
