import T20.CensusKernel
namespace T20.Hull20.Census
noncomputable section
variable {q : Graph} {n d : ℕ} {i u v : Vertex} {p : Equiv.Perm Vertex} {C : Vertex → Bool} {R : Ring} {H : AdjTable}
theorem ordered_indices (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val)
    (cut : ActiveCut (edge q) i u v C) (lt : (p.symm u).val < (p.symm v).val)
    (graphs : ∀ c, Same (detached (edge q) n i u v C c) H) :
    ∃ s r bit, s+2 ≤ r ∧ r<d ∧ ¬(s=0 ∧ r+1=d) ∧ p (vertex s)=u ∧ p (vertex r)=v ∧
      (∀ j, (Nat.blt s (pos R j) && Nat.blt (pos R j) r) = innerArc (edge q) i u v C bit j) ∧
      Same (newEdge q n i R s r) H := by
  obtain ⟨le,ltd,non,bit,hb⟩ := choice_in_order (edge_sym q) link cut lt
  let s := (p.symm u).val
  let r := (p.symm v).val
  have sr : s < r := lt
  have ord (j : Vertex) : edge q i j = true ↔ pos R j < d := by
    rw [inv]; simpa using link.nbr (p.symm j)
  have js (j) : pos R j = s ↔ j = u := by
    rw [inv]; exact ⟨fun e => p.symm.injective (Fin.ext e),fun e => by rw [e]⟩
  have jr (j) : pos R j = r ↔ j = v := by
    rw [inv]; exact ⟨fun e => p.symm.injective (Fin.ext e),fun e => by rw [e]⟩
  have inside (j : Vertex) : (Nat.blt s (pos R j) && Nat.blt (pos R j) r) =
      innerArc (edge q) i u v C bit j := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Nat.blt_eq,innerArc,bne_iff_ne]
    have e (a : edge q i j = true) (ju : j ≠ u) (jv : j ≠ v) :
        s < pos R j ∧ pos R j < r ↔ (C j == bit) = true := by
      rw [← hb j ⟨a,ju,jv⟩,inv]
      simp [s,r,between,Nat.blt_eq]
    constructor
    · intro m
      have a := (ord j).mpr (m.2.trans ltd)
      have ju := mt (js j).mpr m.1.ne'
      have jv := mt (jr j).mpr m.2.ne
      exact ⟨⟨⟨a,ju⟩,jv⟩,(e a ju jv).mp m⟩
    · rintro ⟨⟨⟨a,ju⟩,jv⟩,he⟩
      exact (e a ju jv).mpr he

  have near (j : Vertex) : ((j == i) || (Nat.ble s (pos R j) && Nat.ble (pos R j) r)) =
      ((j == i) || (j == u) || (j == v) || innerArc (edge q) i u v C bit j) := by
    rw [← inside]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.blt_eq,Nat.ble_eq,
      ← js j,← jr j]
    by_cases e : j = i <;> simp [e]; omega
  have back (j : Vertex) : p (vertex (p.symm j).val) = j := by
    rw [show vertex (p.symm j).val = p.symm j from Fin.ext (Nat.mod_eq_of_lt (p.symm j).isLt),p.apply_symm_apply]
  refine ⟨s,r,bit,le,ltd,non,back u,back v,inside,?_⟩
  have eq : newEdge q n i R s r = detached (edge q) n i u v C bit := by
    funext a b
    simp only [newEdge,detached,near,inside]
  rw [eq]
  exact graphs bit


theorem split_at_indices (link : Link (edge q) i d p) (inv : ∀ j, pos R j = (p.symm j).val)
    (cut : ActiveCut (edge q) i u v C) (graphs : ∀ c, Same (detached (edge q) n i u v C c) H) :
    ∃ s r bit, s+2 ≤ r ∧ r<d ∧ ¬(s=0 ∧ r+1=d) ∧
      ActiveCut (edge q) i (p (vertex s)) (p (vertex r)) C ∧
      (∀ j, (Nat.blt s (pos R j) && Nat.blt (pos R j) r) =
        innerArc (edge q) i (p (vertex s)) (p (vertex r)) C bit j) ∧
      Same (detached (edge q) n i (p (vertex s)) (p (vertex r)) C bit) H ∧ Same (newEdge q n i R s r) H := by
  have go {a b : Vertex} (ab : ActiveCut (edge q) i a b C)
      (lt : (p.symm a).val < (p.symm b).val) (keep : ∀ c, Same (detached (edge q) n i a b C c) H) :
      ∃ s r bit, s+2 ≤ r ∧ r<d ∧ ¬(s=0 ∧ r+1=d) ∧
        ActiveCut (edge q) i (p (vertex s)) (p (vertex r)) C ∧
        (∀ j, (Nat.blt s (pos R j) && Nat.blt (pos R j) r) =
          innerArc (edge q) i (p (vertex s)) (p (vertex r)) C bit j) ∧
        Same (detached (edge q) n i (p (vertex s)) (p (vertex r)) C bit) H ∧ Same (newEdge q n i R s r) H := by
    obtain ⟨s,r,bit,sr,rd,z,sa,rb,flags,matchH⟩ := ordered_indices link inv ab lt keep
    refine ⟨s,r,bit,sr,rd,z,?_⟩
    rw [sa,rb]
    exact ⟨ab,flags,keep bit,matchH⟩
  have ne : (p.symm u).val ≠ (p.symm v).val := fun e => cut.2.2.1 (p.symm.injective (Fin.ext e))
  rcases lt_or_gt_of_ne ne with f|f
  · exact go cut f graphs
  · exact go (cut.swap (edge_sym q)) f (fun c => by rw [detached_swap]; exact graphs c)
end
end T20.Hull20.Census
