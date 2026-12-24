import T20.CensusCenterLayer
namespace T20.PackedCensus.Abstract
open T20.Hull20 Finset
open scoped Classical
noncomputable section
def moved (G : AdjTable) (i a b : Vertex) (C : Vertex → Bool) :=
  univ.filter (fun k => innerArc G i a b C true k)
def N (G : AdjTable) (f i a b : Vertex) (C : Vertex → Bool) :=
  detached G f.val i a b C true
theorem mem_moved (G i a b C k) : k ∈ moved G i a b C ↔ innerArc G i a b C true k=true := by simp [moved]
theorem not_move_a (G i a b C) : a ∉ moved G i a b C := by simp [moved,innerArc]
theorem not_move_b (G i a b C) : b ∉ moved G i a b C := by simp [moved,innerArc]
theorem within (G i a b C) : moved G i a b C ⊆ hood G i := by
  intro k hk
  exact hood_mem.mpr (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ((mem_moved _ _ _ _ _ _).mp hk)).1).1).1

theorem fresh_degree {G} {f i a b : Vertex} {C : Vertex → Bool} (ab : a≠b) (ia : i≠a) (ib : i≠b)
    (loop : G i i=false) :
    Census.degree (N G f i a b C) f = (moved G i a b C).card+3 := by
  let M := moved G i a b C
  have e : hood (N G f i a b C) f = insert i (insert a (insert b M)) := by
    ext k
    simp [N,detached,M,mem_moved,Bool.or_eq_true,or_assoc]
  have iM : i ∉ M := fun h => Bool.false_ne_true (loop.symm.trans (hood_mem.mp (within _ _ _ _ _ h)))
  rw [Census.degree,e,card_insert_of_notMem (by simp [ia,ib,iM]),card_insert_of_notMem (by simp [ab,M,not_move_a]),
      card_insert_of_notMem (not_move_b _ _ _ _ _)]

theorem center_degree {G} {f i a b : Vertex} {C : Vertex → Bool} (iv : i≠f) (gone : G i f=false) :
    Census.degree (N G f i a b C) i =
      Census.degree G i+1-(moved G i a b C).card := by
  let U := hood G i
  let M := moved G i a b C
  have e : hood (N G f i a b C) i = insert f (U \ M) := by
    ext k
    rw [hood_mem,mem_insert,mem_sdiff,show k∈U ↔ G i k=true from hood_mem,show k∈M ↔ _ from mem_moved _ _ _ _ _ _]
    by_cases kv : k=f
    · subst k; simp [N,detached,Fin.val_inj,iv]
    by_cases ki : k=i
    · subst k; simp [N,detached,Fin.val_inj,iv]
    simp [N,detached,Fin.val_inj,iv,kv,show (k==i)=false from beq_eq_false_iff_ne.mpr ki]
  have fv : f∉U := fun h => Bool.false_ne_true (gone.symm.trans (hood_mem.mp h))
  have sz : (U \ M).card+M.card=U.card := card_sdiff_add_card_eq_card (within _ _ _ _ _)
  rw [Census.degree,e,card_insert_of_notMem (fun h => fv (mem_sdiff.mp h).1)]
  change _=U.card+1-M.card
  omega

theorem end_degree {G} {f i a b j : Vertex} {C : Vertex → Bool} (endpt : j=a ∨ j=b)
    (ji : j≠i) (jf : j≠f) (gone : G j f=false) :
    Census.degree (N G f i a b C) j = Census.degree G j + 1 := by
  have no : innerArc G i a b C true j = false := by rcases endpt with rfl|rfl <;> simp [innerArc]
  have e : hood (N G f i a b C) j = insert f (hood G j) := by
    ext k
    rw [hood_mem,mem_insert,hood_mem]
    by_cases kv : k=f
    · rcases endpt with rfl|rfl <;> subst k <;> simp [N,detached,Fin.val_inj,jf]
    simp [N,detached,Fin.val_inj,jf,kv,no,show (j==i)=false from beq_eq_false_iff_ne.mpr ji]
  rw [Census.degree,e,card_insert_of_notMem (fun (h : f∈hood G j) => Bool.false_ne_true (gone.symm.trans (hood_mem.mp h)))]
  rfl

theorem outside_degree {G} {f i a b j : Vertex} {C : Vertex → Bool}
    (sym : ∀ x y, G x y=G y x) (iv : i≠f) (ji : j≠i) (jf : j≠f) (ja : j≠a) (jb : j≠b) (gone : G j f=false) :
    Census.degree (N G f i a b C) j = Census.degree G j := by
  let M := innerArc G i a b C true
  have row (k : Vertex) : N G f i a b C j k = if k=f then M j else G j k && !((k==i) && M j) := by
    simp [N,detached,Fin.val_inj,jf,M,show (j==i)=false from beq_eq_false_iff_ne.mpr ji,
      show (j==a)=false from beq_eq_false_iff_ne.mpr ja,show (j==b)=false from beq_eq_false_iff_ne.mpr jb]
  cases mv : M j
  · apply congrArg card
    ext k
    rw [hood_mem,hood_mem,row,mv]
    by_cases kv : k=f <;> simp [kv,gone]
  · have nbr := hood_mem.mp (within G i a b C ((mem_moved _ _ _ _ _ _).mpr mv))
    have old := (sym j i).trans nbr
    let p := Equiv.swap i f
    have e (k) : N G f i a b C j k = G j (p k) := by
      rw [row,mv]
      by_cases kf : k=f
      · subst k; simp [p,old]
      by_cases ki : k=i
      · subst k; simp [p,iv,gone]
      simp [p,kf,Equiv.swap_apply_of_ne_of_ne ki kf,show (k==i)=false from beq_eq_false_iff_ne.mpr ki]
    apply Finset.card_bij (fun k _ => p k) (fun k hk => hood_mem.mpr ((e _).symm.trans (hood_mem.mp hk)))
      (fun _ _ _ _ he => p.injective he)
    intro k hk
    exact ⟨p.symm k,hood_mem.mpr (by rw [e,p.apply_symm_apply];exact hood_mem.mp hk),p.apply_symm_apply _⟩
end
end T20.PackedCensus.Abstract
