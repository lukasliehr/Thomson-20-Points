import T20.SepAnchors
import Mathlib.Data.Finset.Powerset

open Finset
noncomputable section
namespace T20.DegreeEvents
open Separation

def available (i : Label) : Finset Label := univ.erase i
def neighbors (Y : Config) (i : Label) (θ : ℝ) := (available i).filter fun j => θ≤gram Y i j

theorem high_class {Y : Config} {i : Label} {θ : ℝ} {d : ℕ} (h : d≤(neighbors Y i θ).card) :
    ∃ S ⊆ available i, S.card=d ∧ ∀ j∈S, θ ≤ gram Y i j := by
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq h
  exact ⟨S,fun j hj => (mem_filter.mp (hS hj)).1,hc,fun j hj => (mem_filter.mp (hS hj)).2⟩

theorem low_class {Y : Config} {i : Label} {θ : ℝ} {d : ℕ} (hd : d≤19)
    (h : (neighbors Y i θ).card≤d) :
    ∃ S ⊆ available i, S.card=d ∧ ∀ j∈available i \ S, gram Y i j<θ := by
  obtain ⟨S,h₁,h₂,hcard⟩ := exists_subsuperset_card_eq (filter_subset (fun j => θ≤gram Y i j) (available i))
    h (by simpa [available,card_erase_of_mem] using hd)
  exact ⟨S,h₂,hcard,fun j hj => lt_of_not_ge fun he =>
    (mem_sdiff.mp hj).2 (h₁ (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,he⟩))⟩

def mixed (A B : Finset Label) := (A ×ˢ B).image fun p => ({p.1,p.2}:Finset Label)

theorem mixed_card {A B : Finset Label} (h : Disjoint A B) : (mixed A B).card=A.card*B.card := by
  rw [mixed,card_image_iff.mpr,card_product]
  intro p hp q hq he
  change ({p.1,p.2}:Finset Label)={q.1,q.2} at he
  have p₁ : p.1 ∈ ({q.1,q.2}:Finset Label) := by rw [←he]; simp
  have p₂ : p.2 ∈ ({q.1,q.2}:Finset Label) := by rw [←he]; simp
  simp only [mem_insert,mem_singleton] at p₁ p₂
  have d := disjoint_left.mp h
  have a := mem_product.mp hp
  have b := mem_product.mp hq
  exact Prod.ext (p₁.resolve_right (fun e => d a.1 (e ▸ b.2))) (p₂.resolve_left (fun e => d b.1 (e ▸ a.2)))

theorem all_root_pairs {A B U : Finset Label} (h : A∪B=U) (hd : Disjoint A B) :
    U.powersetCard 2 = (A.powersetCard 2 ∪ mixed A B) ∪ B.powersetCard 2 := by
  ext t
  constructor
  · intro ht
    obtain ⟨hs,hh⟩ := mem_powersetCard.mp ht
    obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hh
    have hx : x∈A∪B := h ▸ hs (mem_insert_self _ _)
    have hy : y∈A∪B := h ▸ hs (mem_insert_of_mem (mem_singleton_self _))
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact mem_union_left _ (mem_union_left _ (mem_powersetCard.mpr ⟨by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hx hy,hh⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,pair_comm _ _⟩))
    · exact mem_union_right _ (mem_powersetCard.mpr ⟨by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hx hy,hh⟩)
  · intro ht
    rcases mem_union.mp ht with ht|ht
    · rcases mem_union.mp ht with ht|ht
      · exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans (h ▸ subset_union_left), (mem_powersetCard.mp ht).2⟩
      · obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp ht
        obtain ⟨hx,hy⟩ := mem_product.mp hh
        have hne : x≠y := fun e => disjoint_left.mp hd hx (e ▸ hy)
        exact mem_powersetCard.mpr ⟨by rw [←h]; exact insert_subset_iff.mpr ⟨mem_union_left _ hx,singleton_subset_iff.mpr (mem_union_right _ hy)⟩,by simp [hne]⟩
    · exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans (h ▸ subset_union_right), (mem_powersetCard.mp ht).2⟩

theorem multiplicities {i : Label} {S : Finset Label} (hS : S⊆available i) (d : ℕ) (hc : S.card=d) :
    let U := available i
    let B := U \ S
    (S.powersetCard 2).card=d.choose 2 ∧ (mixed S B).card=d*(19-d) ∧
      (B.powersetCard 2).card=(19-d).choose 2 ∧ (U.powersetCard 3).card=969 := by
  intro U B
  have hU : U.card=19 := by simp [U,available,card_erase_of_mem]
  have hB : B.card=19-d := by rw [show B=U\S by rfl,card_sdiff_of_subset hS,hU,hc]
  have hd : Disjoint S B := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
  rw [card_powersetCard,card_powersetCard,card_powersetCard,mixed_card hd,hB,hU,hc]
  exact ⟨rfl,rfl,rfl,by decide⟩
end T20.DegreeEvents
