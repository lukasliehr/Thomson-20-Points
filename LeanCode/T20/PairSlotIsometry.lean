import T20.PairDomains
import T20.CaseGeometry
namespace T20.Pair
open CaseGeometry Finset
noncomputable section

theorem slot_isometry {m n : ℕ} (fm : FitsRows m) (fn : FitsRows n) (σ : Equiv.Perm Label)
    (h : ∀ i j, adjacent m i j = adjacent n (σ i) (σ j)) (i j : Label) :
    slot m i.val j.val = slot n (σ i).val (σ j).val := by
  have ed (a b : Label) : PackedEdge m a b ↔ PackedEdge n (σ a) (σ b) := by
    change adjacent m a b = true ↔ adjacent n (σ a) (σ b) = true
    rw [h]
  have sh (a b c : Label) : Shared m a b c ↔ Shared n (σ a) (σ b) (σ c) :=
    and_congr (ed a c) (ed b c)
  have ex (P Q : Label → Prop) (eq : ∀ a, P a ↔ Q (σ a)) : (∃ a,P a) ↔ ∃ a,Q a := by
    constructor
    · rintro ⟨a,v⟩; exact ⟨σ a,(eq a).mp v⟩
    · rintro ⟨a,v⟩; exact ⟨σ.symm a,(eq _).mpr (by simpa using v)⟩
  have com := ex _ _ (sh i j)
  have op : Opposite m i j ↔ Opposite n (σ i) (σ j) := ex _ _ fun k =>
    ex _ _ fun l => and_congr (sh i j k) (and_congr (sh i j l) (ed k l))
  have th : ThreeStep m i j ↔ ThreeStep n (σ i) (σ j) := ex _ _ fun k =>
    ex _ _ fun l => and_congr (ed i k) (and_congr (ed k l) (ed j l))
  have fo : FourStep m i j ↔ FourStep n (σ i) (σ j) := ex _ _ fun k =>
    ex _ _ fun l => ex _ _ fun t =>
      and_congr (ed i k) (and_congr (ed k t) (and_congr (ed j l) (ed l t)))
  have eq : (Geometry.sharedVertices m i j).map σ.toEmbedding = Geometry.sharedVertices n (σ i) (σ j) := by
    ext a
    simp only [Finset.mem_map,Geometry.sharedVertices,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨b,v,rfl⟩; exact (sh i j b).mp v
    · intro v; exact ⟨σ.symm a,(sh ..).mpr (by simpa using v),σ.apply_symm_apply _⟩
  have ct : commonCount m i j = commonCount n (σ i) (σ j) := by
    rw [Geometry.commonCount_card,Geometry.commonCount_card,←eq,Finset.card_map]
  rw [slot_semantics m fm,slot_semantics n fn]
  simp only [ed,com,op,th,fo,ct]

theorem slot_symmetric {m : ℕ} (fm : FitsRows m) (sy : ∀ i j, adjacent m i j=adjacent m j i) (i j : Label) :
    slot m i.val j.val=slot m j.val i.val := by
  have ed (a b : Label) : PackedEdge m a b ↔ PackedEdge m b a := by
    change adjacent m a b=true ↔ adjacent m b a=true
    rw [sy a b]
  have sh (k : Label) : Shared m i j k ↔ Shared m j i k := and_comm
  have ex : (∃ k, Shared m i j k) ↔ ∃ k, Shared m j i k := exists_congr sh
  have op : Opposite m i j ↔ Opposite m j i := by
    unfold Opposite
    simp only [sh]
  have th (i j : Label) : ThreeStep m i j → ThreeStep m j i := by
    rintro ⟨k,l,a,b,c⟩
    exact ⟨l,k,c,(ed ..).mp b,a⟩
  have fo (i j : Label) : FourStep m i j → FourStep m j i := by
    rintro ⟨k,l,t,a,b,c,d⟩
    exact ⟨l,k,t,c,d,a,b⟩
  have ct : commonCount m i j = commonCount m j i := by
    unfold commonCount
    simp only [Bool.and_comm (Nat.testBit (adj m i) _)]
  rw [slot_semantics m fm,slot_semantics m fm]
  simp only [ed i j,ex,op,Iff.intro (th i j) (th j i),Iff.intro (fo i j) (fo j i),ct]
#print axioms slot_isometry
end
end T20.Pair
