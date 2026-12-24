import T20.FaceFinance
namespace T20.FaceGraph
open Finset FaceQueue.Prices
noncomputable section
private theorem frcE {α} (z : Nat) (k : Nat → α) : CAP.frcN z k=k z := rfl

theorem slot_zero (m i j : Nat) : Pair.slot m i j=0 ↔ (Pair.adj m i).testBit j=true := by
  rw [← FaceQueue.quickSlot_eq]
  simp only [FaceQueue.quickSlot,frcE]
  split_ifs <;> simp_all <;> omega

def edgeRank {m : Mesh} (ok : check m=true) (e : E) : Fin 190 := ⟨pairNo m e,by
  have v := geomValues ok e 0
  have ord := (edge_list m ok).order e
  change first m e<lastV m e at ord
  simpa only [pairNo,v.2.2.1,v.2.2.2.1] using Pair.Accounting.rank_bound _ _ ord⟩
theorem ends {m : Mesh} (ok : check m=true) (e : E) :
    Pair.firstLabel (edgeRank ok e)=left m e ∧ Pair.secondLabel (edgeRank ok e)=right m e := by
  have v := geomValues ok e 0
  have ord := (edge_list m ok).order e
  change first m e<lastV m e at ord
  simpa only [edgeRank,pairNo,v.2.2.1,v.2.2.2.1] using Pair.endpoint_order _ _ ord

theorem edge_ranks {m : Mesh} (ok : check m=true) : (∀ e,classNo m.mask (edgeRank ok e)=0) ∧
    Function.Injective (edgeRank ok) ∧ ∀ h : Fin 190,classNo m.mask h=0 → ∃ e,edgeRank ok e=h := by
  constructor
  · intro e; unfold classNo
    rw [slot_zero,(ends ok e).1,(ends ok e).2];exact graph_edge ok e
  constructor
  · intro a b eq
    have e := congrArg Fin.val eq
    change pairNo m a=pairNo m b at e
    have v:=(at_edge ok a).2.2.2.2.2.1
    rw [e,(at_edge ok b).2.2.2.2.2.1] at v
    exact Fin.ext (by omega)
  · intro h q
    have ord : FaceLeaf0.firstV h<FaceLeaf0.secondV h := (Pair.endpoint_full h).1
    have adj : adj m (FaceLeaf0.firstV h) (FaceLeaf0.secondV h)=true := (slot_zero ..).mp q
    obtain ⟨e,l,r⟩ := edgeFor ok _ _ ord adj
    refine ⟨e,Fin.ext ?_⟩
    change Pair.rankOf (left m e) (right m e)=h.val
    rw [l,r]
    exact (Pair.endpoint_full h).2.2

theorem radial_sum {m : Mesh} (ok : check m=true) (p : Fin 190 → ℝ) :
    ∑ o:O,p (edgeRank ok (eId m o))/2 = ∑ h : Fin 190, if classNo m.mask h=0 then p h else 0 := by
  rw [sum_pairs ok]
  simp only [((inverses ok).2 _ _).1]
  rw [← sum_filter]
  refine (sum_congr rfl fun e _ => show p (edgeRank ok e)/2+p (edgeRank ok e)/2 = p (edgeRank ok e) by ring).trans ?_
  apply sum_bij (fun e _ => edgeRank ok e)
  · exact fun e _ => mem_filter.mpr ⟨mem_univ _,(edge_ranks ok).1 e⟩
  · exact fun _ _ _ _ eq => (edge_ranks ok).2.1 eq
  · intro h hh; obtain ⟨e,hit⟩ := (edge_ranks ok).2.2 _ (mem_filter.mp hh).2
    exact ⟨e,mem_univ _,hit⟩
  · exact fun _ _ => rfl

def oAt (f : Fin 36) (a : Fin 3) : O := ⟨3*f.val+a.val,by omega⟩
theorem by_face (p : O → ℝ) : (∑ f : Fin 36,∑ a : Fin 3,p (oAt f a)) = ∑ o,p o := by
  have eq (f : Fin 36) (a : Fin 3) : oAt f a=finProdFinEquiv (f,a) := Fin.ext (Nat.add_comm _ _)
  simp_rw [eq]
  exact (Fintype.sum_prod_type _).symm.trans ((finProdFinEquiv : Fin 36 × Fin 3 ≃ O).sum_comp p)
#print axioms radial_sum
end
end T20.FaceGraph
