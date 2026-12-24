import T20.HullContactCount
namespace T20.CaseGeometry.Contact
open Finset ArcPath
open scoped Classical RealInnerProductSpace
noncomputable section
variable {Y : Config} (F : Faceted Y)
def outside (F : Faceted Y) := cliques (graph Y) \ F.tiles
def newFaces (F : Faceted Y) (e : SetOfLabels) :=
  (outside F).filter fun s => (s.powersetCard 2 \ mesh F) = {e}

theorem at_vertex {i j k : Label} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (miss : ({i,j}:SetOfLabels)∈graph Y \ mesh F)
    (hi : 0.425≤product Y i k) (hj : 0.425≤product Y j k)
    (ei : adjacent F.mask i k=true) (ej : adjacent F.mask j k=true) :
    ({i,j,k}:SetOfLabels)∈newFaces F {i,j} := by
  have e := mem_sdiff.mp miss
  have u := (mesh_edge F ik).mpr ei
  have v := (mesh_edge F jk).mpr ej
  have a := (graph_edge Y ik).mpr hi
  have b := (graph_edge Y jk).mpr hj
  have card : ({i,j,k}:SetOfLabels).card=3 := by simp [ij,ik,jk]
  have pairs : ({i,j,k}:SetOfLabels).powersetCard 2 = ({{i,j},{i,k},{j,k}}:Family) := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,mem_powersetCard,ij,ik,jk]
    · have ne1 : ({i,j}:SetOfLabels) ≠ {i,k} := fun p => e.2 (p.symm ▸ u)
      have ne2 : ({i,j}:SetOfLabels) ≠ {j,k} := fun p => e.2 (p.symm ▸ v)
      have ne3 : ({i,k}:SetOfLabels) ≠ {j,k} := by
        intro p
        have t : i∈({j,k}:SetOfLabels) := p ▸ (show i∈({i,k}:SetOfLabels) by simp)
        simp [ij,ik] at t
      rw [card_powersetCard,card]
      simp [ne1,ne2,ne3]; try decide
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card⟩,?_⟩,?_⟩,?_⟩
  · rw [pairs];simp [insert_subset_iff,e.1,a,b]
  · intro t
    exact e.2 (mem_biUnion.mpr ⟨_,t,by rw [pairs];simp⟩)
  · ext q
    rw [pairs]
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind

theorem two_new (hy : admissible Y) (hs : stationary Y) (he : energy Y≤150.881568334)
    (bound : Crossing.ExcludeMarked) {e} (miss : e∈graph Y \ mesh F) :
    2 ≤ (newFaces F e).card := by
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp (mem_sdiff.mp miss).1).1).2
  have cap := Faceted.cap798 hy hs he
  have sep := Separation.cap0778 hy hs he
  have hit {i j : Label} (ij : i≠j) (miss : adjacent F.mask i j=false) (high : 0.425≤product Y i j) :
      Nonempty (Hit Y F i j) :=
    hit_of_missing F hy (fun a b h => (sep a b h).le) (by norm_num : (0:ℝ)≤0.798) cap ij miss high
  have side {i j : Label} (ij : i≠j) (high : 0.4901<⟪Y i,Y j⟫) : adjacent F.mask i j=true := by
    by_contra bad
    have hi : 0.425≤product Y i j := le_of_lt (lt_trans (by norm_num : (0.425:ℝ)<0.4901) high)
    obtain ⟨p⟩ := hit ij (Bool.eq_false_iff.mpr bad) hi
    linarith only [(p.forced hy hs he bound ij hi).1,high]
  have m := mem_sdiff.mp miss
  have high := (graph_edge Y ij).mp m.1
  obtain ⟨p⟩ := hit ij (Bool.eq_false_iff.mpr (mt (mesh_edge F ij).mpr m.2)) high
  obtain ⟨_,_,ix,iy,jx,jy⟩ := p.forced hy hs he bound ij high
  have lift {u v} (w : 0.4901<⟪Y u,Y v⟫) : 0.425≤product Y u v :=
    le_trans (by norm_num : (0.425:ℝ)≤0.4901) w.le
  have a := at_vertex F ij p.ik p.jk miss (lift ix) (lift jx) (side p.ik ix) (side p.jk jx)
  have b := at_vertex F ij p.il p.jl miss (lift iy) (lift jy) (side p.il iy) (side p.jl jy)
  have ne : ({i,j,p.left}:SetOfLabels) ≠ {i,j,p.right} := by
    intro eq
    have t : p.left∈({i,j,p.right}:SetOfLabels) := eq ▸ (show p.left∈({i,j,p.left}:SetOfLabels) by simp)
    simp [p.ik.symm,p.jk.symm,p.distinct] at t
  have sub : ({{i,j,p.left},{i,j,p.right}}:Family) ⊆ newFaces F {i,j} :=
    insert_subset a (singleton_subset_iff.mpr b)
  simpa [ne] using card_le_card sub

theorem outside_count (hy : admissible Y) (hs : stationary Y) (he : energy Y≤150.881568334)
    (bound : Crossing.ExcludeMarked) : 2*(graph Y \ mesh F).card ≤ (outside F).card := by
  let M := graph Y \ mesh F
  have dis : (M:Set SetOfLabels).PairwiseDisjoint (newFaces F) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro s a b
    exact ne (singleton_injective (((mem_filter.mp a).2).symm.trans (mem_filter.mp b).2))
  have sub : M.biUnion (newFaces F) ⊆ outside F := by
    intro s h
    obtain ⟨e,_,p⟩ := mem_biUnion.mp h
    exact (mem_filter.mp p).1
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion dis]
  have h := sum_le_sum (s:=M) (fun _ hm => two_new F hy hs he bound hm)
  simpa [M,Nat.mul_comm] using h
#print axioms outside_count
end
end T20.CaseGeometry.Contact
