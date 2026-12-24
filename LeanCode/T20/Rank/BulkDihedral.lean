import T20.Rank.BulkAt128
namespace T20.Rank.Bulk
open FaceTile Tile RankAngles Shares Dihedral128
noncomputable section

structure LinkedTables (D : Tables) : Prop where
  nodes : ∀ i, Linked (D.nodes i) (slabs i) (129*16)
  cells : ∀ i, Linked (D.cells i) (actualErrors i) (128*19)

theorem fine_cos {D : Tables} (h : LinkedTables D) (i : Index) (p : Corner) (k : K) :
    readN high (here 4 i) (slot 4 i) p (4+k.val) = D.word i p k := by
  have u := (Tables.index i p 2).isLt
  rw [fine_node _ _ (by omega : 4+k.val<16),Tables.word,Tables.node,planes_signed,raw_row,
    h.nodes,add_assoc]

theorem fine_loss {D : Tables} (h : LinkedTables D) (i : Index) (k : K) :
    readE high (here 4 i) (slot 4 i) (7+k.val) = D.loss i k := by
  have hk := (i 2).isLt
  rw [readE,high_bin,high_bin,high_bin,error_of,Tables.loss,Tables.cell,planes_signed,h.cells,
    shifted _ _ _ _ (by omega)]
  congr 1
  change ((i 1).val*128+(i 2).val)*19+(7+k.val) = _
  ring

theorem raises {z : ℤ} {d : FaceCell.Data} {θ : Corner → A → ℤ}
    (h : Pays z d) (angles : ∀ p a, d.theta p a ≤ θ p a)
    (pos : ∀ a, 0 ≤ d.mu a) : Pays z {d with theta := θ} := by
  intro w h0 h1 supp
  refine (h w h0 h1 supp).trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num)))
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (h0 p)
  exact Int.cast_le.mpr (sub_le_sub_right (Finset.sum_le_sum (fun a _ =>
    sub_le_sub_right (mul_le_mul_of_nonneg_left (angles p a) (pos a)) _)) _)

#print axioms fine_cos
#print axioms fine_loss
#print axioms raises
end
end T20.Rank.Bulk
