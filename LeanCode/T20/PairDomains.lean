import T20.PairExclusion
import T20.PairSlotGeometry
import T20.PairGeometry
import T20.PairArchiveRows
import T20.GlobalHull

namespace T20.Pair.Geometry
open Finset T20.Harmonic
open scoped RealInnerProductSpace

def sharedVertices (m : Nat) (i j : Fin 20) := univ.filter (Shared m i j)
theorem commonCount_card (m : Nat) (i j : Fin 20) :
    commonCount m i j = (sharedVertices m i j).card := by
  have all : (List.finRange 20).toFinset = (univ : Finset (Fin 20)) := by decide +kernel
  have idx : (List.finRange 20).map Fin.val = List.range 20 := by decide +kernel
  unfold commonCount sharedVertices
  rw [← idx,List.countP_map,← all,(List.nodup_finRange _).card_eq_countP]
  congr 1
  funext k
  simp [Function.comp,Shared,PackedEdge]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true]
  exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩

/-- Geometric estimates on hull edges, opposite pairs and graph distances from
Sections 13 and 19. The counting and the interval selection are discharged below. -/
structure StrongDomains (m : Nat) (Y : Config) : Prop where
  loop : ∀ i, ¬ PackedEdge m i i
  cap : ∀ i j, i ≠ j → inner ℝ (Y i) (Y j) ≤ 389/500
  edge : ∀ i j, PackedEdge m i j → 5921/20000 ≤ inner ℝ (Y i) (Y j)
  matching : ∀ i k l, k ≠ l → PackedEdge m i k → PackedEdge m i l → PackedEdge m k l →
    425/1000 ≤ inner ℝ (Y i) (Y k) ∨ 425/1000 ≤ inner ℝ (Y i) (Y l)
  nonedge : ∀ i j, i ≠ j → ¬PackedEdge m i j → inner ℝ (Y i) (Y j) ≤ 89/200
  nonopposite : ∀ i j, i ≠ j → ¬PackedEdge m i j → ¬ Opposite m i j → inner ℝ (Y i) (Y j) ≤ 71/200
  threeCommon : ∀ i j, i ≠ j → ¬PackedEdge m i j → 3 ≤ (sharedVertices m i j).card → inner ℝ (Y i) (Y j) ≤ 73/200
  distanceThree : ∀ i j, i ≠ j → ¬PackedEdge m i j → (¬∃ k, Shared m i j k) → inner ℝ (Y i) (Y j) ≤ -(1/25)
  distanceFour : ∀ i j, i ≠ j → ¬PackedEdge m i j → (¬∃ k, Shared m i j k) →
    ¬ThreeStep m i j → inner ℝ (Y i) (Y j) ≤ -(107/250)
  distanceFive : ∀ i j, i ≠ j → ¬PackedEdge m i j → (¬∃ k, Shared m i j k) →
    ¬ThreeStep m i j → ¬FourStep m i j → inner ℝ (Y i) (Y j) ≤ -(161/200)

private theorem common_lower {m Y i j} (H : StrongDomains m Y) (hy : admissible Y)
    (has : ∃ k, Shared m i j k) :
    ((Bern.productBand (1+min 4 (commonCount m i j))).1:ℝ) ≤ inner ℝ (Y i) (Y j) := by
  rw [commonCount_card]
  let S := sharedVertices m i j
  have pos : 0 < S.card := card_pos.mpr (by obtain ⟨k,h⟩ := has; exact ⟨k,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  obtain ⟨T,hT,card⟩ := exists_subset_card_eq (min_le_right 4 S.card)
  let q := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans card)).symm
  let z (k : Fin (min 4 S.card)) : Fin 20 := (q k).val
  have prop (k) : Shared m i j (z k) := (mem_filter.mp (hT (q k).property)).2
  apply common_slot (lt_min (by decide) pos) (min_le_left 4 S.card) (fun k => Y (z k))
    (fun k => hy.2 _) (hy.2 i) (hy.2 j)
  · intro a b h
    exact H.cap _ _ fun e => h (q.injective (Subtype.ext e))
  · exact fun k => ⟨H.edge _ _ (prop k).1,H.edge _ _ (prop k).2⟩

private theorem opposite_lower {m Y i j} (H : StrongDomains m Y) (hy : admissible Y)
    (op : Opposite m i j) : 2 ≤ (sharedVertices m i j).card ∧ -177/250 < inner ℝ (Y i) (Y j) := by
  obtain ⟨k,l,hk,hl,kl⟩ := op
  have diff : k ≠ l := fun e => H.loop l (e ▸ kl)
  have sides (v) (a : PackedEdge m v k) (b : PackedEdge m v l) :
      5921/20000 + 425/1000 ≤ inner ℝ (Y v) (Y k) + inner ℝ (Y v) (Y l) := by
    rcases H.matching _ _ _ diff a b kl with h|h <;> linarith [H.edge _ _ a,H.edge _ _ b]
  refine ⟨one_lt_card_iff.mpr ⟨k,l,mem_filter.mpr ⟨mem_univ _,hk⟩,mem_filter.mpr ⟨mem_univ _,hl⟩,diff⟩,?_⟩
  exact opposite_floor (hy.2 i) (hy.2 j) (hy.2 k) (hy.2 l) (H.cap k l diff)
    (sides i hk.1 hl.1) (sides j hk.2 hl.2)

theorem domains_of_strong {m Y} (fits : FitsRows m) (hy : admissible Y) (H : StrongDomains m Y) :
    Accounting.InMaskDomains m Y := by
  intro i j ij
  rw [slot_semantics m fits i j,dot3_inner]
  have low := neg_one_le_real_inner_of_norm_eq_one (hy.2 i) (hy.2 j)
  by_cases e : PackedEdge m i j
  · simp only [if_pos e]
    norm_num [Bern.productBand]; exact ⟨H.edge i j e,H.cap i j ij.ne⟩
  simp only [if_neg e]
  by_cases c : ∃ k, Shared m i j k
  · simp only [if_pos c]
    by_cases op : Opposite m i j
    · simp only [if_pos op,commonCount_card]
      obtain ⟨hc,hl⟩ := opposite_lower H hy op
      by_cases two : (sharedVertices m i j).card = 2
      · rw [two]; norm_num [Bern.productBand] at ⊢; exact ⟨by linarith only [hl], H.nonedge i j ij.ne e⟩
      · have h3 : 3 ≤ (sharedVertices m i j).card := by omega
        have val : min 4 (sharedVertices m i j).card = 3 ∨ min 4 (sharedVertices m i j).card = 4 := by omega
        rcases val with v|v <;> rw [v] <;> norm_num [Bern.productBand] <;> exact ⟨by linarith only [hl],H.threeCommon i j ij.ne e h3⟩
    · simp only [if_neg op]
      refine ⟨common_lower H hy c,?_⟩
      have pos : 0 < (sharedVertices m i j).card := card_pos.mpr (by obtain ⟨k,h⟩ := c; exact ⟨k,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
      rw [commonCount_card]
      let n := min 4 (sharedVertices m i j).card
      have hn : 1 ≤ n := by dsimp [n]; omega
      have hn4 : n ≤ 4 := min_le_left _ _
      change _ ≤ ((Bern.productBand (1+n)).2:ℝ)
      have up := H.nonopposite i j ij.ne e op
      interval_cases n <;> norm_num [Bern.productBand] at ⊢ <;> exact up
  · simp only [if_neg c]
    by_cases three : ThreeStep m i j
    · simp only [if_pos three]; norm_num [Bern.productBand]; exact ⟨low,H.distanceThree i j ij.ne e c⟩
    simp only [if_neg three]
    by_cases four : FourStep m i j
    · simp only [if_pos four]; norm_num [Bern.productBand]; exact ⟨low,H.distanceFour i j ij.ne e c three⟩
    · simp only [if_neg four]; norm_num [Bern.productBand]; exact ⟨low,H.distanceFive i j ij.ne e c three four⟩

/-- A supporting height above 0.805 implies the edge floor used by every pair record. -/
theorem edge_floor_of_cap {Y : Config} (hy : admissible Y)
    (cap : ∀ n : V, ‖n‖ = 1 → ∃ k, 805/1000 < inner ℝ n (Y k))
    {i j : Fin 20} (face : ∃ n : V, ‖n‖=1 ∧ inner ℝ n (Y i) = inner ℝ n (Y j) ∧
      ∀ k, inner ℝ n (Y k) ≤ inner ℝ n (Y i)) :
    5921/20000 < inner ℝ (Y i) (Y j) := by
  obtain ⟨n,hn,eq,maximal⟩ := face
  obtain ⟨k,hk⟩ := cap n hn
  have h := hk.trans_le (maximal k)
  have bound := edge_product_of_support hn (hy.2 i) (hy.2 j) (by norm_num : (0:ℝ) ≤ 805/1000) h (eq ▸ h)
  norm_num at bound ⊢
  exact bound

/-- An archive row on the pair route is incompatible with a low-energy configuration,
including after the census labelling permutation. -/
theorem geometric_exclusion (a : Routing.Addressed) (ha : a ∈ Routing.addressed)
    (i : Nat) (hi : i < a.block.size) (route : Routing.bytes a.block.routes i 1 = 0)
    (Y : Config) (hy : admissible Y) (σ : Equiv.Perm (Fin 20))
    (geo : StrongDomains (Routing.bytes a.block.masks (80*i) 80) (Y ∘ σ)) :
    150881568334/(10:ℝ)^9 < energy Y := by
  have same : Congruent (Y ∘ σ) Y := ⟨LinearIsometryEquiv.refl ℝ V,σ,fun _ => rfl⟩
  have adm := admissible_congruent same hy
  rw [← energy_congruent same]
  exact c19_pair_excludes a ha i hi route _ adm (domains_of_strong (fits_at a ha i hi) adm geo)

#print axioms domains_of_strong
#print axioms edge_floor_of_cap
#print axioms geometric_exclusion
end T20.Pair.Geometry
