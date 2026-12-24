import T20.GeometryDegreeEvents

open Finset
noncomputable section
namespace T20.FaceCount
open Separation

abbrev Edges := Finset (Finset Label)
def triangles (E : Edges) := ((univ : Finset Label).powersetCard 3).filter fun t => t.powersetCard 2 ⊆ E
def incident (E : Edges) (e : Finset Label) := (triangles E).filter fun t => e ⊆ t
def H (E : Edges) : ℤ := (triangles E).card-2*(E.card:ℤ)+72

theorem triangles_mono {F E : Edges} (h : F⊆E) : triangles F ⊆ triangles E := by
  intro t ht
  obtain ⟨h3,hF⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨h3,hF.trans h⟩

theorem deletion (E : Edges) {e : Finset Label} (he : e∈E) (h2 : e.card=2) :
    H (E.erase e) = H E+2-(incident E e).card := by
  have eq : triangles (E.erase e) = (triangles E).filter fun t => ¬e⊆t := by
    ext t
    simp only [triangles,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨ht,hs⟩
      exact ⟨⟨ht,hs.trans (erase_subset _ _)⟩,fun h => notMem_erase _ _ (hs (mem_powersetCard.mpr ⟨h,h2⟩))⟩
    · rintro ⟨⟨ht,hs⟩,hn⟩
      exact ⟨ht,fun f hf => mem_erase.mpr ⟨fun z => hn ((z ▸ mem_powersetCard.mp hf).1),hs hf⟩⟩
  have counts : (incident E e).card+(triangles (E.erase e)).card=(triangles E).card := by
    rw [eq,incident]
    exact card_filter_add_card_filter_not _
  have hedge := card_erase_add_one he
  unfold H
  omega

/-- Triangle losses across several deletions are bounded by counting each
removed triangle at any one of its removed edges. -/
theorem monotone {E F : Edges} (hsub : F⊆E)
    (hdeg : ∀ e∈E,(incident E e).card≤2) : H E≤H F := by
  have tri := triangles_mono hsub
  have cover : triangles E \ triangles F ⊆ (E\F).biUnion (incident E) := by
    intro t ht
    obtain ⟨hE,hF⟩ := mem_sdiff.mp ht
    obtain ⟨h3,hAll⟩ := mem_filter.mp hE
    have hmiss : ¬t.powersetCard 2 ⊆ F := fun h => hF (mem_filter.mpr ⟨h3,h⟩)
    obtain ⟨e,het,hef⟩ := not_subset.mp hmiss
    exact mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨hAll het,hef⟩,mem_filter.mpr ⟨hE,(mem_powersetCard.mp het).1⟩⟩
  have lost := (card_le_card cover).trans (card_biUnion_le.trans
    (sum_le_sum fun e he => hdeg e (mem_sdiff.mp he).1))
  have nc := card_le_card tri
  have ne := card_le_card hsub
  simp only [card_sdiff_of_subset tri,card_sdiff_of_subset hsub, sum_const,smul_eq_mul] at lost
  unfold H
  omega
end T20.FaceCount
