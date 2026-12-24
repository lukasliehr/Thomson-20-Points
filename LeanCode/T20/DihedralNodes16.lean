import T20.DihedralNode16X0
import T20.DihedralNode16X1
import T20.DihedralNode16X2
import T20.DihedralNode16X3
import T20.DihedralNode16X4
import T20.DihedralNode16X5
import T20.DihedralNode16X6
import T20.DihedralNode16X7
import T20.DihedralNode16X8
import T20.DihedralNode16X9
import T20.DihedralNode16X10
import T20.DihedralNode16X11
import T20.DihedralNode16X12
import T20.DihedralNode16X13
import T20.DihedralNode16X14
import T20.DihedralNode16X15
import T20.DihedralNode16X16
namespace T20.Dihedral
theorem vertices16 : ∀ i j k, verifyNode16 i j k := by
  intro i
  fin_cases i
  · exact verifiedNode0
  · exact verifiedNode1
  · exact verifiedNode2
  · exact verifiedNode3
  · exact verifiedNode4
  · exact verifiedNode5
  · exact verifiedNode6
  · exact verifiedNode7
  · exact verifiedNode8
  · exact verifiedNode9
  · exact verifiedNode10
  · exact verifiedNode11
  · exact verifiedNode12
  · exact verifiedNode13
  · exact verifiedNode14
  · exact verifiedNode15
  · exact verifiedNode16
#print axioms vertices16
end T20.Dihedral
