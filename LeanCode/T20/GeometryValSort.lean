import T20.GeometryValDefs

/-! Sort labels so that the pole is first and all chosen vertices precede
the remaining vertices. No geometric symmetry is needed. -/

noncomputable section
namespace T20.Valence
open Finset T20.Inner T20.Separation

def key (pole : I) (A : Finset I) (i : I) : ℕ :=
  if i = pole then 0 else if i ∈ A then 1 else 2

def order (pole : I) (A : Finset I) : Equiv.Perm I := Tuple.sort (key pole A)

theorem ordered_count (pole : I) (A : Finset I) (j : I) (v : ℕ) :
    j.val < (univ.filter (fun i => key pole A i ≤ v)).card ↔
      key pole A (order pole A j) ≤ v := by
  have he := Tuple.lt_card_le_iff_apply_le_of_monotone (j:=j) (a:=v)
    (Tuple.monotone_sort (key pole A))
  have hcard : (univ.filter (fun i => (key pole A ∘ order pole A) i ≤ v)).card =
      (univ.filter (fun i => key pole A i ≤ v)).card := by
    simp only [card_filter]
    exact Equiv.sum_comp (order pole A) (fun i => if key pole A i ≤ v then (1:ℕ) else 0)
  exact hcard ▸ (show j.val < (univ.filter (fun i => (key pole A ∘ order pole A) i ≤ v)).card ↔
    key pole A (order pole A j) ≤ v from he)

theorem pole_order (pole : I) (A : Finset I) (j : I) :
    order pole A j = pole ↔ j = 0 := by
  have h := ordered_count pole A j 0
  have eq : ∀ i, key pole A i ≤ 0 ↔ i = pole :=
    fun i => by unfold key; split_ifs <;> simp_all
  have he : univ.filter (fun i => key pole A i ≤ 0) = {pole} := Finset.ext fun i => by simp [eq]
  rw [he, card_singleton, Nat.lt_one_iff, eq] at h
  exact h.symm.trans (show j.val = 0 ↔ j = 0 from ⟨fun e => Fin.ext e, fun e => by rw [e]; rfl⟩)

theorem first_order {pole : I} {A : Finset I} (hp : pole ∉ A) (j : I) :
    order pole A j = pole ∨ order pole A j ∈ A ↔ j.val ≤ A.card := by
  have h := ordered_count pole A j 1
  have eq : ∀ i, key pole A i ≤ 1 ↔ i = pole ∨ i ∈ A :=
    fun i => by unfold key; split_ifs <;> simp_all
  have he : univ.filter (fun i => key pole A i ≤ 1) = insert pole A :=
    Finset.ext fun i => by simp [eq]
  rw [he, card_insert_of_notMem hp, Nat.lt_succ_iff, eq] at h
  exact h.symm

theorem stationarity {Y : Config} (hs : stationary Y) (σ : Equiv.Perm I) :
    stationary (Y ∘ σ) := by
  intro i
  exact (Equiv.sum_comp σ (fun j => forceTerm (Y (σ i)) (Y j))).trans (hs _)

theorem kind_zero (d : ℕ) : kind d 0 = 2 := by simp [kind]

theorem kind_ne {i : I} (d : ℕ) (h : i ≠ 0) : kind d i ≠ 2 := by
  simp only [kind, if_neg h]
  split <;> decide

theorem ordered_classes {d : ℕ} {i j k : I} (h : i < j) (g : j < k) :
    (i = 0 ∧ ((kind d j = 0 ∧ kind d k = 0) ∨ (kind d j = 0 ∧ kind d k = 1) ∨
      (kind d j = 1 ∧ kind d k = 1))) ∨
    (i ≠ 0 ∧ kind d i ≠ 2 ∧ kind d j ≠ 2 ∧ kind d k ≠ 2) := by
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  have hk : k ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt g)
  by_cases hi : i = 0
  · simp only [hi, true_and, ne_eq, not_true_eq_false, false_and, or_false, kind,
      if_neg hj, if_neg hk]
    have g' : j.val < k.val := g
    split_ifs <;> first | decide | omega
  · exact .inr ⟨hi,kind_ne d hi,kind_ne d hj,kind_ne d hk⟩

end T20.Valence

