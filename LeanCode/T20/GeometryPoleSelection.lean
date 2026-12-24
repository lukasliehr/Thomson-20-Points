import T20.GeometryPoleAccounting
import T20.GeometryValSelection
open Finset
noncomputable section
namespace T20.Valence
open Separation T20.Inner
theorem marked_bound (D : Data) (M : Mark) (valid : M.Valid D) (bal : Data.balanced D.d=true)
    {Y : Config} (ha : admissible Y) (hs : stationary Y) (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.778)
    (pole : I) (S : Finset I) (hS : S⊆DegreeEvents.available pole) (hcard : S.card=D.d)
    (A : ∀ j∈S,(D.spans 0).contains (gram Y pole j))
    (B : ∀ j∈DegreeEvents.available pole \ S,(D.spans 1).contains (gram Y pole j))
    (C : ∀ i j,i ≠ j → (D.spans 2).contains (gram Y i j)) :
    (D.income:ℝ)/2^48+M.price*((∑ j∈S,gram Y pole j)-S.card*M.mean) ≤ energy Y := by
  let σ := order pole S
  have bad : pole∉S := fun h => notMem_erase _ _ (hS h)
  have hp : σ 0=pole := (pole_order pole S 0).2 rfl
  have hall (j : I) (hj : j≠0) : σ j ≠ pole := fun e => hj ((pole_order pole S j).mp e)
  have hz : admissible (Y∘σ) := ⟨ha.1.comp σ.injective,fun j=>ha.2 (σ j)⟩
  have hD : D.domain (Y∘σ) := by
    intro i j hij
    have hj : j≠0 := ne_of_gt ((Fin.zero_le _).trans_lt hij)
    by_cases hi : i=0
    · subst i
      have hkey := first_order bad j
      change σ j = pole ∨ σ j∈S ↔ j.val≤S.card at hkey
      rw [hcard] at hkey
      change (D.spans (edge (kind D.d 0) (kind D.d j))).contains (gram Y (σ 0) (σ j))
      rw [hp,kind_zero]
      by_cases ht : σ j∈S
      · simpa [edge,kind,hj,hkey.mp (Or.inr ht)] using A _ ht
      · have hgt : ¬j.val≤D.d := fun he => (hkey.mpr he).elim (hall j hj) ht
        simpa [edge,kind,hj,hgt] using B _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hall j hj,mem_univ _⟩,ht⟩)
    · simpa [Data.classes,edge,kind_ne D.d hi,kind_ne D.d hj,gram] using
        C (σ i) (σ j) (σ.injective.ne hij.ne)
  have hc : ∀ i j, i≠j → gram (Y∘σ) i j≤0.778 := fun i j h => hcap _ _ (σ.injective.ne h)
  have hmem (j : I) : D.classes j=0 ↔ σ j∈S := by
    by_cases hj : j=0
    · subst j
      simp only [Data.classes,kind_zero,hp]
      simp [bad]
    · have h := first_order bad j
      change σ j=pole ∨ σ j∈S ↔ j.val≤S.card at h
      rw [hcard,or_iff_right (hall j hj)] at h
      simp only [Data.classes,kind,if_neg hj]
      by_cases e : j.val≤D.d
      · simp [e,h.mpr e]
      · simp [e,show σ j∉S from fun v => e (h.mp v)]
  have amount : D.markedSum (Y∘σ) M = M.price*((∑ j∈S,gram Y pole j)-S.card*M.mean) := by
    unfold Data.markedSum
    simp only [hmem,show ∀j,gram (Y∘σ) 0 j=gram Y pole (σ j) from fun j => by simp [gram,hp]]
    rw [Equiv.sum_comp σ (fun j => if j∈S then M.price*(gram Y pole j-M.mean) else 0)]
    simp [←mul_sum,sum_sub_distrib]
  have h := D.energy_fee (Y∘σ) M valid bal hz (stationarity hs σ) hD hc
  rwa [amount,order_energy] at h
end T20.Valence
