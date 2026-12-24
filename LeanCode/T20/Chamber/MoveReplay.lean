import T20.Chamber.MoveNear
import T20.Chamber.MoveCell
import T20.Chamber.MoveLines
import T20.Rank.MaskLow
namespace T20.Chamber.Move.Local
open Finset CaseGeometry Tile FaceBinning
open T20.Rank.Tile (Knot Controls Scale weights knotOf point possible Estimates checkLine subindex)
open T20.Rank.Bulk (Pays)
noncomputable section

open FaceTile FaceWide Routing
open T20.Rank.Bulk (origin GridLines endpoints slot here slot_index)
open T20.Rank.Traverse (Tape Pointer nested low table table_ok LowPos Backed)
def panel (r : R) (f : Fin 36) (B : GridLines) (p : Position) : Face where
  mu a := matrixWord r (500+(tip r f a).val)
  lam k := Tile.lam r (Tile.pick r f (Tile.axis k)) (Tile.exponent k)
  line a q b := B a (origin p a * 8 + q.val) b
  threshold := marginWord r f

def stored (r : R) (f : Fin 36) (l : Level) := panel r f (lines r f l)

theorem endpoint_value (r : R) (f : Fin 36) (l : Scale) (B : GridLines) (i : Index) :
    (fun a => (panel r f B (here l i)).line a (FaceTile.index (slot l i) a)) = T20.Rank.Bulk.endpoints l B i := by
  funext a
  change B a (cubeIndex (here l i) (slot l i) a) = B a (indices l i a)
  rw [slot_index]
  rfl

theorem words_as_cell (r : R) (f : Fin 36) (l : Scale) (B : GridLines) (i : Index) (D : Layer) :
    asCell (panel r f B (here l i)) D (here l i) (slot l i) =
    words r f D (Tile.indices l i) (T20.Rank.Bulk.endpoints l B i) := by
  rw [←endpoint_value r f l B i]
  rfl

def lines8 (r : R) (f : Fin 36) (l : Level) (p : Position) (a : A) :=
  let i := origin p a * 8
  let row := T20.Rank.Bulk.Block.row (lineWord r f a) (T20.Rank.Bulk.Block.pickPart l.castSucc i)
  bytes row (16*(i%64)) 128

theorem line_slice (r : R) (f : Fin 36) (l : Level) (p : Position) (a : A) (q : Bin) (b : Bool) :
    FaceSparse.Sliced.limb (lines8 r f l p a) q b = (stored r f l p).line a q b := by
  have y : 8*(2*q.val+b.toNat) + 8 ≤ 128 := by cases b <;> simp <;> omega
  have pick : T20.Rank.Bulk.Block.pickPart l.castSucc (origin p a*8+q.val) = T20.Rank.Bulk.Block.pickPart l.castSucc (origin p a*8) := by
    unfold T20.Rank.Bulk.Block.pickPart
    split_ifs <;> first | rfl | omega
  have off : 16*((origin p a*8)%64)+8*(2*q.val+b.toNat) =
      8*(2*((origin p a*8+q.val)%64)+b.toNat) := by omega
  simp only [stored,panel,lines,FaceSparse.Sliced.limb,FaceBanks.Sliced.field,lines8,
    nested _ _ _ y,pick,off]

theorem patched (r : R) (f : Fin 36) (l : Level) (p : Position) :
    FaceWide.Fast.patched (stored r f l p) (lines8 r f l p) = stored r f l p := by
  have h : (fun a q b => FaceSparse.Sliced.limb (lines8 r f l p a) q b) =
      (stored r f l p).line := funext fun a => funext fun q => funext fun b => line_slice r f l p a q b
  rw [FaceWide.Fast.patched,h]

def replay (r : R) (f : Fin 36) (l : Level) (p : Position) (table : Kernel.Table)
    (gs : List Compact) :=
  FaceRoot.packGroups gs (Fast.calculate (stored r f l p) (lines8 r f l p) table)

theorem of_replay {r f l p table gs L}
    (h : Backed L p table) (result : replay r f l p table gs=true) :
    ∃ u, Columns u (original L p) ∧ FaceSparse.selectedRun (stored r f l p) u gs = true := by
  obtain ⟨u,columns,matchTable⟩ := h
  refine ⟨u,columns,?_⟩
  rw [FaceSparse.selectedRun,FaceRoot.packGroups_eq]
  rw [replay,FaceRoot.packGroups_eq] at result
  have valid := Fast.calculate_ok result
  rw [patched] at valid
  exact Kernel.accepted matchTable (decoded L p u stripes columns stripes_checked) (data_bounds L p) valid

#print axioms of_replay
end
end T20.Chamber.Move.Local
