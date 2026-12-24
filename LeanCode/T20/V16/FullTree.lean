import T20.V16.OrderedRoot
import T20.V16.OrderedIdentity
import T20.V16.FullSign
namespace T20.Bern.HullDegreeT0
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem sign_of_ordered_tree (h : Sorted.SafeOn small Sorted.origin lo aux) : V16.Sign box slack negDet :=
  V16.Code.full_sign V16.Code.chartH V16.Code.bh (by decide : 0<scale) cone_ok
    (sign_of_sorted h) V16.Code.matchedH0
#print axioms sign_of_ordered_tree
end T20.Bern.HullDegreeT0
