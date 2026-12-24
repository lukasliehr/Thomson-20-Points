import T20.Rank.BulkCell
namespace T20.Rank.Bulk
open Finset FaceTile FacePlan FaceSparse
noncomputable section

theorem group_pays {F : Face} {u : Payload} {l : Layer} {t : Position}
    (cols : Columns u (original l t)) {gs : List Compact}
    (ok : selectedRun F u gs = true) {g : Compact} (member : g ∈ gs)
    (j : Lane) (sel : g.bits.testBit j.val = true) :
    Pays F.threshold (asCell F l t j) := by
  intro w h0 h1 support
  rw [selectedRun,FaceRoot.packGroups_eq,FaceEnum.packed_eq] at ok
  have hs : 0 ≤ ∑ c,w c*((original l t).support c j:ℝ) := by
    simp only [original,Int.cast_add,mul_add,sum_add_distrib,←sum_mul,h1,one_mul]
    exact support
  have hm := mean_of_run F l t u stripes _ cols stripes_checked ok _ (List.mem_map.mpr ⟨g,member,rfl⟩)
    j ((inflate_bit _ _).trans sel) w h0 h1 hs
  simpa only [original_value,FaceCell.mean,mul_add,mul_div_assoc',sum_add_distrib,sum_div] using hm

/-- Only a positively weighted dihedral needs to match the physical table. -/
theorem Pays.transfer {z : ℤ} {d e : FaceCell.Data} (h : Pays z d)
    (lines : d.line=e.line) (weights : d.mu=e.mu) (factors : d.lam=e.lam)
    (angles : d.theta=e.theta) (left : d.pos=e.pos) (right : d.neg=e.neg)
    (support : d.support=e.support) (slack : d.supportErr=e.supportErr)
    (pay : ∀ k, e.lam k ≠ 0 → (∀ i, d.cosine i k=e.cosine i k) ∧ d.dihed k=e.dihed k) :
    Pays z e := by
  have line : FaceCell.lineAt d = FaceCell.lineAt e := by
    funext i
    simp only [FaceCell.lineAt,lines]
  have num : FaceCell.numerator d = FaceCell.numerator e := by
    funext i
    simp only [FaceCell.numerator,FaceCell.charge,weights,factors,angles,left,right]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    by_cases u : e.lam k=0
    · rw [u,zero_mul,zero_mul]
    · rw [(pay k u).1 i,(pay k u).2]
  unfold Pays at h
  rw [line,num,support,slack] at h
  exact h

#print axioms group_pays
#print axioms Pays.transfer
end
end T20.Rank.Bulk
