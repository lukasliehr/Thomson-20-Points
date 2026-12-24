import T20.HullRelabelGeometry
import T20.PairSlotIsometry
namespace T20.CaseGeometry
open Finset
noncomputable section

theorem Hull.relabel {m n : ℕ} {Y : Config} (H : Hull n Y) (fm : Pair.FitsRows m) (fn : Pair.FitsRows n)
    (σ : Equiv.Perm Label) (iso : ∀ i j, adjacent m i j=adjacent n (σ i) (σ j)) : Hull m (Y∘σ) := by
  classical
  have rev (s : Finset Label) : (s.map σ.symm.toEmbedding).map σ.toEmbedding=s := by simp [Finset.map_map]
  have range_eq : Set.range (Y∘σ) = Set.range Y := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨σ i,rfl⟩
    · rintro ⟨i,rfl⟩; refine ⟨σ.symm i,?_⟩; simp
  constructor
  · intro i j; exact (iso i j).trans ((H.symmetric _ _).trans (iso j i).symm)
  · intro i; exact (iso i i).trans (H.loopless _)
  · rw [range_eq,H.boundary]
    ext p
    simp only [Set.mem_iUnion,exists_prop]
    constructor
    · rintro ⟨s,hs,hp⟩
      refine ⟨s.map σ.symm.toEmbedding,(face_relabel σ iso _).mpr (by rwa [rev]),?_⟩
      rwa [cell_relabel,rev]
    · rintro ⟨s,hs,hp⟩
      exact ⟨s.map σ.toEmbedding,(face_relabel σ iso _).mp hs,(cell_relabel σ Y s) ▸ hp⟩
  · intro s hs t ht
    rw [cell_relabel,cell_relabel,cell_relabel,Finset.map_inter]
    exact H.intersections _ ((face_relabel σ iso _).mp hs) _ ((face_relabel σ iso _).mp ht)
  · intro s hs
    obtain ⟨n,d,hn,hd,on,upper⟩ := H.support _ ((face_relabel σ iso _).mp hs)
    exact ⟨n,d,hn,hd,fun i hi => on _ (mem_map.mpr ⟨i,hi,rfl⟩),fun i => upper _⟩
  · intro i j edge
    have eq := congrArg Finset.card (incidence_relabel σ iso i j)
    rw [Finset.card_map] at eq
    exact eq.trans (H.twoIncidences _ _ ((iso i j) ▸ edge))
  · intro i j ij missing high
    obtain ⟨x,y,v,w,lo⟩ := H.nonedgeHigh (σ i) (σ j) (σ.injective.ne ij) ((iso i j) ▸ missing) high
    refine ⟨σ.symm x,σ.symm y,(tri_relabel σ iso _ _ _).mpr (by simpa using v),
      (tri_relabel σ iso _ _ _).mpr (by simpa using w),?_⟩
    simpa [product] using lo
  · intro i j k h; exact H.atMostOneWeak _ _ _ ((tri_relabel σ iso _ _ _).mp h)
  · intro i j k h; exact H.supportNonnegative _ _ _ ((tri_relabel σ iso _ _ _).mp h)
  · exact angles_relabel σ Y iso H.symmetric H.angles
  · intro i j k l kl h g
    exact H.opposite _ _ _ _ (σ.injective.ne kl) ((tri_relabel σ iso _ _ _).mp h) ((tri_relabel σ iso _ _ _).mp g)
  · intro i j ij
    dsimp only
    rw [Pair.slot_isometry fm fn σ iso]
    rcases lt_or_gt_of_ne (σ.injective.ne ij.ne) with o|o
    · exact H.pairs _ _ o
    · rw [Pair.slot_symmetric fn H.symmetric (σ i) (σ j)]
      change _ ≤ product Y (σ i) (σ j) ∧ product Y (σ i) (σ j) ≤ _
      rw [show product Y (σ i) (σ j)=product Y (σ j) (σ i) from real_inner_comm _ _]
      exact H.pairs _ _ o
#print axioms Hull.relabel
end
end T20.CaseGeometry
