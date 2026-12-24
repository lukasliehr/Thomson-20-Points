import T20.CensusHistSound
namespace T20.Hull20.Census
open Finset
open scoped Classical
noncomputable section
def degree (G : AdjTable) (i : Vertex) := (hood G i).card
def histogram (G : AdjTable) := degreeSum (support G) (degree G)

theorem degree_lt {G : AdjTable} (m : Mesh G) (i : Vertex) (hi : i ∈ support G) :
    degree G i < (support G).card := by
  have h : hood G i ⊆ (support G).erase i := fun j hj => mem_erase.mpr
    ⟨fun eq => by simpa [eq,m.loop] using hj,
      mem_support.mpr ⟨i,(m.sym _ _).trans (hood_mem.mp hj)⟩⟩
  exact (card_le_card h).trans_lt (card_erase_lt_of_mem hi)

theorem erase_two {S : Finset Vertex} {d : Vertex → Nat} (hd : ∀ j ∈ S, d j < 20)
    {i j : Vertex} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    ∃ x y, x ≤ y ∧ ((x = d i ∧ y = d j) ∨ (x = d j ∧ y = d i)) ∧
      multiplicity (degreeSum S d) x ≠ 0 ∧
      multiplicity (degreeSum S d-degUnit x) y ≠ 0 ∧
      degreeSum S d-degUnit x-degUnit y = degreeSum ((S.erase i).erase j) d := by
  by_cases e : d i ≤ d j
  · have hm := mem_erase.mpr ⟨ne.symm,hj⟩
    exact ⟨_,_,e,Or.inl ⟨rfl,rfl⟩,present hd hi,by
      rw [removeUnit hi]; exact present (fun a ha => hd a (mem_of_mem_erase ha)) hm,by
      rw [removeUnit hi,removeUnit hm]⟩
  · have hm := mem_erase.mpr ⟨ne,hi⟩
    exact ⟨_,_,by omega,Or.inr ⟨rfl,rfl⟩,present hd hj,by
      rw [removeUnit hj]; exact present (fun a ha => hd a (mem_of_mem_erase ha)) hm,by
      rw [removeUnit hj,removeUnit hm,show (S.erase j).erase i = (S.erase i).erase j by ext k; simp [and_left_comm]]⟩

theorem degreeSum_erase_add {S : Finset Vertex} {d : Vertex → Nat} {i : Vertex} (hi : i ∈ S) :
    degreeSum (S.erase i) d + degUnit (d i) = degreeSum S d :=
  Finset.sum_erase_add _ _ hi

theorem histogram_change {G : AdjTable} {u v a b : Vertex} (h : Contractible G u v a b) :
    let M := merge G u v
    let d := degree G
    let S := ((support G).erase v).erase u
    histogram M = degreeSum ((S.erase a).erase b) d + degUnit (d a-1) +
      degUnit (d b-1) + degUnit (d u+d v-4) := by
  intro M d S
  let d' := degree M
  have us : u ∈ (support G).erase v := mem_erase.mpr ⟨h.distinct,mem_support.mpr ⟨v,h.edge⟩⟩
  have mem (i : Vertex) (he : i=a ∨ i=b) : i ∈ S :=
    let ⟨iu,iv,ui,_⟩ := h.marker he
    mem_erase.mpr ⟨iu,mem_erase.mpr ⟨iv,mem_support.mpr ⟨u,(h.sym _ _).trans ui⟩⟩⟩
  have ha := mem a (Or.inl rfl)
  have hb := mem_erase.mpr ⟨h.ab.symm,mem b (Or.inr rfl)⟩
  have eq : degreeSum ((S.erase a).erase b) d' = degreeSum ((S.erase a).erase b) d := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨ib,ia,iu,iv,_⟩ := (show i ≠ b ∧ i ≠ a ∧ i ≠ u ∧ i ≠ v ∧ i ∈ support G by simpa [S] using hi)
    have e := h.row_size iu iv
    simp only [ia,ib,or_self,ite_false,Nat.add_zero] at e
    exact congrArg degUnit e
  have row (i : Vertex) (e : i = a ∨ i = b) : d' i = d i-1 := by
    obtain ⟨iu,iv,_⟩ := h.marker e
    have t := h.row_size iu iv
    change (hood _ _).card = (hood _ _).card - 1
    rw [if_pos e] at t
    exact Nat.eq_sub_of_add_eq t
  have head : d' u = d u+d v-4 := Nat.eq_sub_of_add_eq h.head_size
  unfold histogram
  rw [h.merge_support]
  change degreeSum ((support G).erase v) d' = _
  rw [← degreeSum_erase_add (d:=d') us,← degreeSum_erase_add (d:=d') ha,
    ← degreeSum_erase_add (d:=d') hb,eq,row a (Or.inl rfl),row b (Or.inr rfl),head]
  omega

end
end T20.Hull20.Census
