import T20.HullContactFaces
import T20.GeometryCountMargins
namespace T20.CaseGeometry.Contact
open Finset
open scoped Classical
noncomputable section

abbrev SetOfLabels := Finset Label
abbrev Family := Finset SetOfLabels
def mesh {Y : Config} (F : Faceted Y) : Family :=
  F.tiles.biUnion (Finset.powersetCard 2)
def graph (Y : Config) : Family := (univ.powersetCard 2).filter fun e =>
  ∀ i∈e, ∀ j∈e, i≠j → 0.425≤product Y i j
def cliques (G : Family) : Family := (univ.powersetCard 3).filter fun s => s.powersetCard 2 ⊆ G

theorem mesh_size {Y : Config} {F : Faceted Y} {e} (h : e∈mesh F) : e.card=2 := by
  obtain ⟨_,_,p⟩ := mem_biUnion.mp h
  exact (mem_powersetCard.mp p).2

theorem mesh_edge {Y : Config} (F : Faceted Y) {i j : Label} (ij : i≠j) :
    ({i,j}:SetOfLabels) ∈ mesh F ↔ adjacent F.mask i j=true := by
  rw [F.edge,mesh,mem_biUnion]
  simp [mem_powersetCard,ij,insert_subset_iff]

theorem graph_edge (Y : Config) {i j : Label} (ij : i≠j) :
    ({i,j}:SetOfLabels) ∈ graph Y ↔ 0.425 ≤ product Y i j := by
  have sym : product Y j i=product Y i j := real_inner_comm ..
  simp [graph,mem_powersetCard,ij,ij.symm,sym]

def containing (S : Family) (e : SetOfLabels) := S.filter fun s => e∈s.powersetCard 2
def inside (E : Family) (s : SetOfLabels) := E.filter fun e => e∈s.powersetCard 2

theorem swap (S E : Family) : ∑ s∈S,(inside E s).card=∑ e∈E,(containing S e).card := by
  simp only [inside,containing,card_filter]
  rw [sum_comm]

variable {Y : Config} (F : Faceted Y) (hy : admissible Y) (hs : stationary Y) (hu : energy Y≤150.881568334)
include hy hs hu

theorem incident_pair {e : SetOfLabels} (h : e∈mesh F) :
    (containing F.tiles e).card = 2 := by
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp (mesh_size h)
  have edge := (mesh_edge F ij).mp h
  let L := univ.filter fun k => triangle F.mask i j k
  let f : Label → SetOfLabels := fun k => {i,j,k}
  have count : L.card=2 := F.two_incident hy (by norm_num : (0:ℝ)≤0.798)
    (Faceted.cap798 hy hs hu) (F.all_faces hy hs hu) _ _ edge
  have image : containing F.tiles {i,j}=L.image f := by
    ext s
    constructor
    · intro h
      obtain ⟨h,sub⟩ := mem_filter.mp h
      have w := (mem_powersetCard.mp sub).1
      obtain ⟨k,ik,jk,rfl⟩ := third_of_tile (F.tile_card h) ij (w (by simp)) (w (by simp))
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,F.tile_triangle ij ik jk h⟩,rfl⟩
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      have tri := (mem_filter.mp hk).2
      exact mem_filter.mpr ⟨F.all_faces hy hs hu (triangle_in_faces F.mask_sym tri),
        mem_powersetCard.mpr ⟨by simp [f], by simp [ij]⟩⟩
  rw [image,card_image_of_injOn,count]
  intro k hk l _ eq
  have t := (mem_filter.mp hk).2
  have mem : k∈f l := eq ▸ (show k∈f k by simp [f])
  simpa [f,t.2.2.1,t.2.1.symm] using mem

theorem inside_count (E : Family) (sub : E⊆mesh F) :
    ∑ s∈F.tiles,(inside E s).card=2*E.card := by
  rw [swap]
  rw [sum_congr rfl (fun e he => incident_pair F hy hs hu (sub he))]
  simp [Nat.mul_comm]

theorem mesh_card : (mesh F).card=54 := by
  have h := inside_count F hy hs hu _ (Finset.Subset.refl (mesh F))
  have term (s) (hs : s ∈ F.tiles) : (inside (mesh F) s).card=3 := by
    have eq : inside (mesh F) s=s.powersetCard 2 := by
      ext e
      exact mem_filter.trans ⟨fun a => a.2,fun a => ⟨mem_biUnion.mpr ⟨s,hs,a⟩,a⟩⟩
    rw [eq,card_powersetCard,F.tile_card hs];decide
  rw [sum_congr rfl term,sum_const,smul_eq_mul,(F.physical_faces hy hs hu).1] at h
  omega
#print axioms mesh_card
end
end T20.CaseGeometry.Contact
