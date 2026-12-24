import T20.Dihedral128.Roots
import T20.DihedralPlanes
namespace T20.Dihedral128
open T20.Dihedral T20.Dihedral.Scalar T20.Dihedral.Planes
noncomputable section
def axis128 (j : Nat) : Scalar.Axis := ⟨Scalar.knot 32 j,Scalar.knot 32 (j+1),(roots (Fin.ofNat 129 (j+1)):ℤ)+1⟩
def mask16 (w j : Nat) := (w >>> (16*j)) &&& 65535
def part (masks i : Nat) := (masks >>> (4*i)) &&& 15
def selectC (m : Nat) (x y z : Scalar.Axis) (word base : Nat) (mask : Nat) :=
  (if mask.testBit 0 then check m 1 x y z (signed word base) else true) &&
  (if mask.testBit 1 then check m 3 x y z (signed word (base+1)) else true) &&
  (if mask.testBit 2 then check m 5 x y z (signed word (base+2)) else true) &&
  (if mask.testBit 3 then check m 7 x y z (signed word (base+3)) else true)
def selectV (m i j k word base mask : Nat) :=
  (if mask.testBit 0 then nodeCut m i j k 1 (signed word base) else true) &&
  (if mask.testBit 1 then nodeCut m i j k 3 (signed word (base+1)) else true) &&
  (if mask.testBit 2 then nodeCut m i j k 5 (signed word (base+2)) else true) &&
  (if mask.testBit 3 then nodeCut m i j k 7 (signed word (base+3)) else true)
def checkedCells (i start n data masks : Nat) := CAP.frcN data fun buf => CAP.frcN masks fun flags =>
  fixed (axis128 i) fun x => CAP.Enum.allBelow (fun j => fixed (axis128 (start+j)) fun y =>
    CAP.frcN (chunk flags j 64) fun fm => if fm=0 then true else CAP.frcN (chunk buf j (128*19)) fun row =>
    CAP.Enum.allBelow (fun k => CAP.frcN (mask16 fm k) fun m => if m=0 then true else CAP.frcN (chunk row k 19) fun w =>
      fixed (axis128 k) fun z => selectC 32 x y z w 7 (part m 0) && selectC 32 y z x w 11 (part m 1) && selectC 32 z x y w 15 (part m 2)) 128) n
def checkedNodes (i start n data masks : Nat) := CAP.frcN data fun buf => CAP.frcN masks fun flags =>
  CAP.Enum.allBelow (fun j => CAP.frcN ((flags >>> (16*129*j)) &&& ((1 <<< (16*129))-1)) fun fm =>
    if fm=0 then true else CAP.frcN (chunk buf j (129*16)) fun row =>
    CAP.Enum.allBelow (fun k => CAP.frcN (mask16 fm k) fun m => if m=0 then true else CAP.frcN (chunk row k 16) fun w =>
      selectV 32 i (start+j) k w 4 (part m 0) && selectV 32 (start+j) k i w 8 (part m 1) && selectV 32 k i (start+j) w 12 (part m 2)) 129) n
end
end T20.Dihedral128
