import T20.Contact.OrderedRoot
import T20.Contact.OrderedIdentity
import T20.Contact.FullSign
namespace T20.Bern.FaceH425PT0
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem sign_of_ordered_tree (h : Sorted.SafeOn small Sorted.origin lo aux) : Sign box slack negDet :=
  Counts.Code.full_sign Counts.Code.chartH Counts.Code.bh (by decide : 0<scale) cone_ok
    (sign_of_sorted h) Counts.Code.matchedH0
#print axioms sign_of_ordered_tree
end T20.Bern.FaceH425PT0
