import T20.FaceRootReplay
import T20.FaceSparsePlane
import T20.FaceBankCheck
namespace T20.FaceHybrid
open FaceTile FacePlan
noncomputable section
structure Data where
  sparse : FaceSparse.Page
  root : FaceRoot.BatchPage
def rootMask (p : Data) (i : Nat) (f : Fin 36) :=
  (unpack (faceRecord p.sparse.plan i f) (directory p.sparse.plan i f) 0 rootPos).priceMask
def groups (p : Data) (i : Nat) (f : Fin 36) := FaceRoot.parts (FaceRoot.record p.root.data i f)
def linked (p : Data) (i : Nat) (f : Fin 36) := CAP.frcN (rootMask p i f) fun m =>
  m &&& FaceRoot.unionBits (groups p i f) == m
theorem root_bit {p i f} (link : linked p i f=true) (j : Lane) (yes : (rootMask p i f).testBit j.val=true) :
    ∃ g∈groups p i f,g.bits.testBit j.val=true := by
  change ((rootMask p i f) &&& FaceRoot.unionBits (groups p i f) == rootMask p i f)=true at link
  have q := congrArg (fun n : Nat => n.testBit j.val) (beq_iff_eq.mp link)
  apply (FaceRoot.in_union _ _).mp
  simpa only [Nat.testBit_and,yes,Bool.true_and] using q
end
end T20.FaceHybrid
