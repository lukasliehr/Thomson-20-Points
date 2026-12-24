import T20.GeometryValDefs
import T20.SepTripleBudget
import CAP.Schema.ThreePoint.Triples

/-! The ordered-label accounting identity of Section 4.3. -/
noncomputable section
namespace T20.Inner
open Finset CAP.ThreePoint

abbrev Products := I → I → ℝ
abbrev Triple := I → I → I → ℝ

def pairs (f : Products) : ℝ := ∑ i, ∑ j, if i < j then f i j else 0
def triples (f : Triple) : ℝ := ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then f i j k else 0

def shareSum (s : Triple) (i j : I) : ℝ :=
  ∑ k, if i ≠ k ∧ j ≠ k then s i j k else 0

def shares (s : Triple) (i j k : I) := s i j k + s i k j + s j k i

theorem share_point (s : Triple) (i j k : I) :
    (if i < j then if i ≠ k ∧ j ≠ k then s i j k else 0 else 0) =
    (if i < j ∧ j < k then s i j k else 0) +
    (if i < k ∧ k < j then s i j k else 0) +
    (if k < i ∧ i < j then s i j k else 0) := by
  simp only [ne_eq, ← Fin.val_inj, Fin.lt_def]
  split_ifs <;> first | omega | simp

theorem pairs_mono {f g : Products} (h : ∀ i j, i < j → f i j ≤ g i j) :
    pairs f ≤ pairs g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => by split <;> first | exact le_rfl | exact h i j ‹_›

theorem triples_mono {f g : Triple} (h : ∀ i j k, i < j → j < k → f i j k ≤ g i j k) :
    triples f ≤ triples g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => by
    split_ifs with e
    · exact h i j k e.1 e.2
    · exact le_rfl

theorem pairs_add (f g : Products) :
    pairs (fun i j => f i j + g i j) = pairs f + pairs g := by
  simp only [pairs, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem triples_add (f g : Triple) :
    triples (fun i j k => f i j k + g i j k) = triples f + triples g := by
  simp only [triples, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem share_identity (s : Triple) : pairs (shareSum s) = triples (shares s) := by
  have h (i j : I) : (if i < j then shareSum s i j else 0) =
      ∑ k, (if i < j then if i ≠ k ∧ j ≠ k then s i j k else 0 else 0) := by
    by_cases e : i < j <;> simp [e, shareSum]
  simp only [pairs, h, share_point, sum_add_distrib]
  unfold shares
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (sum3_swap23 (fun i j k => if i < j ∧ j < k then s i k j else 0)))
      (sum3_perm312 (fun i j k => if i < j ∧ j < k then s j k i else 0))).trans
    (by
      rw [triples_add, triples_add]
      rfl)

/-- The two corrections allow both the inner quadratic penalty and the
additional signed force terms of the exterior certificate. -/
theorem account {Y : Config} (s M c g : Triple) (R Z e eps : Products) (C0 Z0 : ℝ)
    (hR : 0 ≤ C0 + pairs R + triples M)
    (hZ : 0 ≤ Z0 + pairs Z)
    (hp : ∀ i j, i < j → shareSum s i j + R i j + Z i j ≤
      ‖Y i - Y j‖⁻¹ + e i j + eps i j)
    (ht : ∀ i j k, i < j → j < k → c i j k + M i j k ≤
      shares s i j k + g i j k) :
    triples c - C0 - Z0 - pairs eps ≤ energy Y + pairs e + triples g := by
  have a := pairs_mono (f := fun i j => shareSum s i j + R i j + Z i j)
    (g := fun i j => ‖Y i - Y j‖⁻¹ + e i j + eps i j) hp
  have b := triples_mono (f := fun i j k => c i j k + M i j k)
    (g := fun i j k => shares s i j k + g i j k) ht
  simp only [pairs_add, share_identity, triples_add] at a b
  change _ ≤ pairs (fun i j => ‖Y i - Y j‖⁻¹) + pairs e + triples g
  linarith only [a, b, hR, hZ]

end T20.Inner

