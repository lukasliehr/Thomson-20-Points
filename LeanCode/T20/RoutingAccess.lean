import T20.Routing
import T20.RoutingLookup00
import T20.RoutingLookup01
import T20.RoutingLookup02
import T20.RoutingLookup03
import T20.RoutingLookup04
import T20.RoutingLookup05
import T20.RoutingLookup06
import T20.RoutingLookup07
import T20.RoutingLookup08
import T20.RoutingLookup09
import T20.RoutingLookup10
import T20.RoutingLookup11
import T20.RoutingLookup12
import T20.RoutingLookup13
import T20.RoutingLookup14
import T20.RoutingLookup15
import T20.RoutingLookup16
import T20.RoutingLookup17
import T20.RoutingLookup18
import T20.RoutingLookup19
import T20.RoutingLookup20
import T20.RoutingLookup21
import T20.RoutingLookup22
import T20.RoutingLookup23
import T20.RoutingLookup24
import T20.RoutingLookup25
import T20.RoutingLookup26
import T20.RoutingLookup27
import T20.RoutingLookup28
import T20.RoutingLookup29
import T20.RoutingLookup30
import T20.RoutingLookup31
import T20.RoutingLookup32
namespace T20.Routing
set_option maxRecDepth 200000
noncomputable def addressed : List Addressed := lookupGroup0 ++ (lookupGroup1 ++ (lookupGroup2 ++ (lookupGroup3 ++ (lookupGroup4 ++ (lookupGroup5 ++ (lookupGroup6 ++ (lookupGroup7 ++ (lookupGroup8 ++ (lookupGroup9 ++ (lookupGroup10 ++ (lookupGroup11 ++ (lookupGroup12 ++ (lookupGroup13 ++ (lookupGroup14 ++ (lookupGroup15 ++ (lookupGroup16 ++ (lookupGroup17 ++ (lookupGroup18 ++ (lookupGroup19 ++ (lookupGroup20 ++ (lookupGroup21 ++ (lookupGroup22 ++ (lookupGroup23 ++ (lookupGroup24 ++ (lookupGroup25 ++ (lookupGroup26 ++ (lookupGroup27 ++ (lookupGroup28 ++ (lookupGroup29 ++ (lookupGroup30 ++ (lookupGroup31 ++ (lookupGroup32))))))))))))))))))))))))))))))))
theorem same_archive : addressed.map Addressed.block = archive := rfl
theorem every_assignment : ∀ a ∈ addressed, ∀ i < a.block.size, Assigned a i := appendRows lookupGroup0_ok (appendRows lookupGroup1_ok (appendRows lookupGroup2_ok (appendRows lookupGroup3_ok (appendRows lookupGroup4_ok (appendRows lookupGroup5_ok (appendRows lookupGroup6_ok (appendRows lookupGroup7_ok (appendRows lookupGroup8_ok (appendRows lookupGroup9_ok (appendRows lookupGroup10_ok (appendRows lookupGroup11_ok (appendRows lookupGroup12_ok (appendRows lookupGroup13_ok (appendRows lookupGroup14_ok (appendRows lookupGroup15_ok (appendRows lookupGroup16_ok (appendRows lookupGroup17_ok (appendRows lookupGroup18_ok (appendRows lookupGroup19_ok (appendRows lookupGroup20_ok (appendRows lookupGroup21_ok (appendRows lookupGroup22_ok (appendRows lookupGroup23_ok (appendRows lookupGroup24_ok (appendRows lookupGroup25_ok (appendRows lookupGroup26_ok (appendRows lookupGroup27_ok (appendRows lookupGroup28_ok (appendRows lookupGroup29_ok (appendRows lookupGroup30_ok (appendRows lookupGroup31_ok (lookupGroup32_ok))))))))))))))))))))))))))))))))
#print axioms every_assignment
end T20.Routing
