import T20.Rank.BulkRead
namespace T20.Rank.Bulk
open FaceTile Tile RankAngles Shares Dihedral128
noncomputable section

theorem high_bin (i : Index) (a : A) :
    cubeIndex (here 4 i) (slot 4 i) a = (i a).val := by
  rw [slot_index]
  exact Nat.div_one _

theorem high_node (i : Index) (p : Corner) (a : A) :
    nodeIndex (here 4 i) (slot 4 i) p a = (Tables.index i p a).val := by
  rw [nodeIndex,high_bin,Tables.index,Dihedral.bumpNode]
  cases (p.val.testBit a.val) <;> rfl

theorem node_of (i : Fin 129) : high.node i.val = slabs i := by
  have e : Fin.ofNat 129 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [high,e]

theorem error_of (i : Fin 128) : high.error i.val = actualErrors i := by
  have e : Fin.ofNat 128 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [high,e]

theorem fine_error (i : Index) (k : ℕ) :
    readE high (here 4 i) (slot 4 i) k = errors i k := by
  rw [readE,high_bin,high_bin,high_bin,error_of,errors,FineCells.field,fine_signed]
  rfl

theorem fine_node (i : Index) (p : Corner) {k : ℕ} (hk : k<16) :
    readN high (here 4 i) (slot 4 i) p k =
    FacePilot.signed (nodeRows (Tables.index i p 0) (Tables.index i p 1).val)
      32 ((Tables.index i p 2).val*16+k) := by
  rw [readN,high_node,high_node,high_node,node_of,raw_row]
  have hz := (Tables.index i p 2).isLt
  rw [shifted _ _ _ _ (by omega)]
  change _ = FacePilot.signed _ 32 ((Tables.index i p 1).val*(129*16) + ((Tables.index i p 2).val*16+k))
  congr 1
  change ((Tables.index i p 1).val*129+(Tables.index i p 2).val)*16+k = _
  ring

theorem fine_support (i : Index) (p : Corner) :
    readN high (here 4 i) (slot 4 i) p 3 =
    FineCells.supAt (m:=32) nodeRows (i 0) (i 1) (i 2) p := by
  rw [fine_node _ _ (by decide : 3<16),FineCells.supAt,fine_signed]
  rfl

theorem fine_angle (i : Index) (p : Corner) (a : A) :
    readN high (here 4 i) (slot 4 i) p a.val ≤
    FineCells.wordAt (m:=32) nodeRows (i 0) (i 1) (i 2) a p := by
  rw [fine_node _ _ (by omega : a.val<16)]
  exact angle_lower _ _ _

#print axioms fine_angle
#print axioms fine_support
end
end T20.Rank.Bulk
