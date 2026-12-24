import T20.GeometryOuterCrossRadial
import T20.SepAnchors

/-! Signed multiplier terms, the crossing polynomial and incidence accounting. -/
open Finset T20.Inner CAP.ThreePoint
noncomputable section
namespace T20.Crossing
open T20.Separation T20.GeometryDiagonal
open Edge Kind Site

def shift : Edge → ℝ → ℝ
  | S, u => penalty u
  | D, u => -(0.850*(u-0.425))
  | _, _ => 0

def corrections (Y : Config) (i j : Label) := shift (edge i j) (gram Y i j)

def force (Y : Config) (i j k : Label) :=
  if i = j then 0 else mult (edge i j) (vertex i) (gram Y i j) * Separation.forceProj Y i j k

theorem force_sum {Y : Config} (hs : stationary Y) : sum3 (force Y) = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases h : i = j <;> simp [force,h,←mul_sum, Separation.proj_sum hs]

theorem force_total {Y : Config} (hs : stationary Y) :
    pairs (rootPair (force Y)) + triples (rootMixed (force Y)) = 0 := by
  have h := (root_identity (force Y)).trans (force_sum hs)
  simpa only [rootConst, show ∀ i, force Y i i i = 0 from fun i => by simp [force],
    sum_const_zero, zero_add] using h

theorem force_pair {Y : Config} (ha : admissible Y) {i j : Label} (hij : i < j) :
    ‖Y i - Y j‖⁻¹ + rootPair (force Y) i j =
      ‖Y i - Y j‖⁻¹ * charge (edge i j) (gram Y i j) := by
  have h₁ := Separation.proj_anchor ha hij.ne
  have h₂ := Separation.proj_anchor ha hij.ne'
  simp only [rootPair, force, if_neg hij.ne, if_neg hij.ne', if_true, Separation.proj_self, mul_zero,
    add_zero, charge, ends_order hij, edge_symm j i, Separation.gram_symm Y j i,
    norm_sub_rev (Y j) (Y i)] at h₂ ⊢
  linear_combination (mult (edge i j) (vertex i) (gram Y i j)/2) * h₁ +
    (mult (edge i j) (vertex j) (gram Y i j)/2) * h₂

theorem pair_cut (f : Products) (h : ∀ i j, i < j → 4 ≤ j.val → f i j = 0) :
    pairs f = f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  let s := ({0,1,2,3} : Finset Label)
  have hs : ∀ x : Label, x ∉ s → 4 ≤ x.val := by decide +revert
  have he : pairs f = ∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0 :=
    calc
      _ = ∑ i ∈ s, ∑ j, if i < j then f i j else 0 :=
        (sum_subset (subset_univ s) (fun i _ hi => sum_eq_zero (fun j _ =>
          if h0 : i < j then by rw [if_pos h0, h i j h0 ((hs i hi).trans h0.le)]
          else if_neg h0))).symm
      _ = _ := sum_congr rfl fun i _ =>
        (sum_subset (subset_univ s) (fun j _ hj =>
          if h0 : i < j then by rw [if_pos h0, h i j h0 (hs j hj)]
          else if_neg h0)).symm
  rw [he]
  simp +decide [s, Finset.sum_insert, add_assoc]

theorem crossing_nonneg {Y : Config} (hm : Marked Y 0 1 2 3) : 0 ≤ pairs (corrections Y) := by
  have h (i j : Label) (hij : i < j) (hj : 4 ≤ j.val) : corrections Y i j = 0 := by
    simp [corrections, edge, not_lt.mpr hj]
    split <;> rfl
  rw [pair_cut _ h]
  change 0 ≤ -(0.850*(gram Y 0 1-0.425)) + penalty (gram Y 0 2) +
    penalty (gram Y 0 3) + penalty (gram Y 1 2) + penalty (gram Y 1 3) -
    0.850*(gram Y 2 3-0.425)
  linarith only [Constraints.crossing hm]

def mu : ℝ := scaled scaleMu

def pairExtra (Y : Config) (i j : Label) :=
  rootPair (force Y) i j - mu * corrections Y i j

theorem extra_nonpos {Y : Config} (hs : stationary Y) (hm : Marked Y 0 1 2 3) :
    pairs (pairExtra Y) + triples (rootMixed (force Y)) ≤ 0 := by
  have hmu : 0 ≤ mu := by norm_num [mu,scaled,scaleMu,scale]
  have e : pairs (pairExtra Y) = pairs (rootPair (force Y)) - mu*pairs (corrections Y) := by
    simp only [pairs,pairExtra,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp
  linarith only [e,force_total hs,mul_nonneg hmu (crossing_nonneg hm)]

theorem all_labels {i j k l : Label} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ∃ σ : Equiv.Perm Label, σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = l := by
  have h : Function.Injective ![i,j,k,l] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij,hkl,hik,hil,hjk,hjl,
      hij.symm,hkl.symm,hik.symm,hil.symm,hjk.symm,hjl.symm]
  exact
    let f : Fin 4 → Label := fun n => ⟨n.val,by omega⟩
    have hf : Function.Injective f := fun _ _ he => Fin.ext (congrArg (fun x : Label => x.val) he)
    let ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f _ hf h
    ⟨σ,hσ 0,hσ 1,hσ 2,hσ 3⟩

theorem stationary_perm {Y : Config} (hs : stationary Y) (σ : Equiv.Perm Label) :
    stationary (Y ∘ σ) :=
  fun i => (Equiv.sum_comp σ (fun k => forceTerm (Y (σ i)) (Y k))).trans (hs (σ i))

theorem all_of_fixed
    (H : ∀ (Y : Config), admissible Y → stationary Y → Separated Y →
      Marked Y 0 1 2 3 → 150.881568334 < energy Y) : ExcludeMarked := by
  intro Y ha hs hc i j k l hij hkl hik hil hjk hjl hm
  obtain ⟨σ,h0,h1,h2,h3⟩ := all_labels hij hkl hik hil hjk hjl
  exact
    have hc' : Congruent (Y ∘ σ) Y := ⟨LinearIsometryEquiv.refl ℝ V,σ,fun _ => rfl⟩
    have hm' : Marked (Y ∘ σ) 0 1 2 3 := by
      simpa only [Marked,gram,Function.comp_apply,h0,h1,h2,h3] using hm
    (H _ (admissible_congruent hc' ha) (stationary_perm hs σ)
      (fun _ _ e => hc _ _ (σ.injective.ne e)) hm').trans_eq (energy_congruent hc')

end T20.Crossing

