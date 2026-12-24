import T20.FaceLeaf0Projection
import T20.FaceLeaf0Real
namespace T20.FaceLeaf0
open Finset
noncomputable section
abbrev Corner := Fin 8
structure Cube where
  fine : Bool
  x : Fin (n fine)
  y : Fin (n fine)
  z : Fin (n fine)

def ci (b : Cube) : Nat := b.y.val*n b.fine+b.z.val
def ni (b : Cube) (i : Corner) : Nat := (b.y.val+(i.val.testBit 1).toNat)*(n b.fine+1)+b.z.val+(i.val.testBit 2).toNat
def cSlab (b : Cube) := es b.fine b.x.val
def nSlab (b : Cube) (i : Corner) := ns b.fine (b.x.val+(i.val.testBit 0).toNat)

theorem indexBounds (b : Cube) : ci b < rows (cSlab b) ∧ ∀ i, ni b i < rows (nSlab b i) := by
  rcases b with ⟨fine,x,y,z⟩
  cases fine <;> revert x y z <;> decide +kernel

end
end T20.FaceLeaf0
