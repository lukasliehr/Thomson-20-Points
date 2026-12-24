import T20.FaceLeaf0FineLayout
import T20.FinePhysicalCells
import T20.Grid.N16Complete
namespace T20.FaceLeaf0
noncomputable section
def n16 (i j k : Fin 17) (w : Nat) := Support8.readI32 (FacePilot16.Data.node i) ((j.val*17+k.val)*16+w)
def rowAgreement (i : Fin 17) := ∀ j k : Fin 17,
    n16 i j k 3 = FineCells.signed (GridAngle.row16 i j.val) (k.val*16+3) ∧
    ∀ a : Axis, n16 i j k a.val = (GridAngle.angularWord (GridAngle.row16 i j.val) k.val a.val:ℤ)

theorem actual_sup (AGR : ∀ i, rowAgreement i) (x y z : Fin 16) (i : Corner) :
    rawSupport (nSlab (fineCube x y z) i) (ni (fineCube x y z) i) = FineCells.supAt (m:=4) GridAngle.row16 x y z i :=
  ((fineFields x y z i 0 0).2.1).trans ((AGR _ _ _).1)
theorem actual_ang (AGR : ∀ i, rowAgreement i) (x y z : Fin 16) (i : Corner) (a : Axis) :
    node (fineCube x y z) i ⟨a.val,by omega⟩ = FineCells.wordAt (m:=4) GridAngle.row16 x y z a i :=
  ((fineFields x y z i a 0).2.2.1).trans ((AGR _ _ _).2 a)
end
end T20.FaceLeaf0
