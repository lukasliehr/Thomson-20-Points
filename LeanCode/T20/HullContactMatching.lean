import T20.HullContactExtra
namespace T20.CaseGeometry.Contact
open Finset
open scoped Classical
noncomputable section

variable {Y : Config} (F : Faceted Y)

def CountComparison (Y : Config) : Prop :=
  FaceCount.H425P.budget ≤ energy Y +
    FaceCount.H425P.linear (graph Y).card (cliques (graph Y)).card 0

private theorem exchange (S T : Family) : (S \ T).card+T.card = (T \ S).card+S.card := by
  rw [card_sdiff_add_card,card_sdiff_add_card,union_comm]

def weak (F : Faceted Y) := mesh F \ graph Y

theorem outside_mesh (s : SetOfLabels) (h : s ∈ F.tiles) (bad : s∉cliques (graph Y)) :
    1≤(inside (weak F) s).card := by
  have contra : ¬ s.powersetCard 2 ⊆ graph Y := fun sub =>
    bad (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,F.tile_card h⟩,sub⟩)
  obtain ⟨e,hs,no⟩ := not_subset.mp contra
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨s,h,hs⟩,no⟩,hs⟩⟩

theorem at_most_one (hy : admissible Y) (hs : stationary Y) (he : energy Y≤150.881568334)
    (bound : Crossing.ExcludeMarked) (budget : CountComparison Y)
    (t : SetOfLabels) (ht : t∈F.tiles) : (inside (weak F) t).card≤1 := by
  by_contra! two
  let G := graph Y
  let T := cliques G
  have strict : (F.tiles \ T).card < 2*(weak F).card := by
    have pos (s : SetOfLabels) (h : s∈F.tiles) :
        (if s∉T then 1 else 0) ≤ (inside (weak F) s).card := by
      split
      · exact outside_mesh F s h ‹_›
      · exact Nat.zero_le _
    have lt := sum_lt_sum pos ⟨t,ht,by split <;> omega⟩
    have sub : weak F ⊆ mesh F := sdiff_subset
    have eq : F.tiles.filter (fun s => s∉T) = F.tiles \ T := by ext; simp
    rw [←card_filter,eq,inside_count F hy hs he _ sub] at lt
    exact lt
  have lower := outside_count F hy hs he bound
  have upper : T.card+72≤2*G.card := FaceCount.H425P.integer_count (W:=0) he budget
  have a := exchange F.tiles T
  have b := exchange (mesh F) G
  rw [(F.physical_faces hy hs he).1] at a
  rw [mesh_card F hy hs he] at b
  change 2*(G \ mesh F).card ≤ (T \ F.tiles).card at lower
  unfold weak at strict
  dsimp only [G,T] at *
  omega

theorem matching (hy : admissible Y) (hs : stationary Y) (he : energy Y≤150.881568334)
    (bound : Crossing.ExcludeMarked) (budget : CountComparison Y) : WeakMatching F := by
  rintro i j k tri ⟨h1,h2⟩
  have h := F.all_faces hy hs he (triangle_in_faces F.mask_sym tri)
  have ub := at_most_one F hy hs he bound budget _ h
  have ij := tri.1
  have ik := tri.2.2.1.symm
  have jk := tri.2.1
  have ne : ({i,j}:SetOfLabels) ≠ {i,k} := by
    intro eq
    have t : j∈({i,k}:SetOfLabels) := eq ▸ (show j∈({i,j}:SetOfLabels) by simp)
    simp [ij.symm,jk] at t
  have e : ({i,j}:SetOfLabels) ∈ weak F :=
    mem_sdiff.mpr ⟨(mesh_edge F ij).mpr tri.2.2.2.1,mt (graph_edge Y ij).mp h1.not_ge⟩
  have f : ({i,k}:SetOfLabels) ∈ weak F :=
    mem_sdiff.mpr ⟨(mesh_edge F ik).mpr ((F.mask_sym ..).trans tri.2.2.2.2.2),mt (graph_edge Y ik).mp h2.not_ge⟩
  have sub : ({{i,j},{i,k}}:Family) ⊆ inside (weak F) {i,j,k} :=
    insert_subset (mem_filter.mpr ⟨e,by simp [mem_powersetCard,ij]⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨f,by simp [mem_powersetCard,ik]⟩))
  have a := (card_le_card sub).trans ub
  simp [ne] at a

theorem incidence (hy : admissible Y) (hs : stationary Y) (he : energy Y≤150.881568334)
    (bound : Crossing.ExcludeMarked) (budget : CountComparison Y) : MeshEstimates F :=
  F.incidence_of_crossing hy hs he bound (matching F hy hs he bound budget)
#print axioms incidence
end
end T20.CaseGeometry.Contact
