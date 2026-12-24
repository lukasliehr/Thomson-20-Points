import T20.RoutingAccess
import T20.FaceQueueComplete
import T20.FaceQueueLocated00
import T20.FaceQueueLocated01
import T20.FaceQueueLocated02
import T20.FaceQueueLocated03
import T20.FaceQueueLocated04
import T20.FaceQueueLocated05
import T20.FaceQueueLocated06
import T20.FaceQueueLocated07
import T20.FaceQueueLocated08
import T20.FaceQueueLocated09
import T20.FaceQueueLocated10
import T20.FaceQueueLocated11
import T20.FaceQueueLocated12
import T20.FaceQueueLocated13
import T20.FaceQueueLocated14
import T20.FaceQueueLocated15
import T20.FaceQueueLocated16
import T20.FaceQueueLocated17
import T20.FaceQueueLocated18
import T20.FaceQueueLocated19
import T20.FaceQueueLocated20
import T20.FaceQueueLocated21
import T20.FaceQueueLocated22
import T20.FaceQueueLocated23
import T20.FaceQueueLocated24
import T20.FaceQueueLocated25
import T20.FaceQueueLocated26
import T20.FaceQueueLocated27
import T20.FaceQueueLocated28
import T20.FaceQueueLocated29
import T20.FaceQueueLocated30
import T20.FaceQueueLocated31
import T20.FaceQueueLocated32
namespace T20.FaceQueue
set_option maxRecDepth 100000
noncomputable def locations : List AddressedBatch := locGroup0 ++ (locGroup1 ++ (locGroup2 ++ (locGroup3 ++ (locGroup4 ++ (locGroup5 ++ (locGroup6 ++ (locGroup7 ++ (locGroup8 ++ (locGroup9 ++ (locGroup10 ++ (locGroup11 ++ (locGroup12 ++ (locGroup13 ++ (locGroup14 ++ (locGroup15 ++ (locGroup16 ++ (locGroup17 ++ (locGroup18 ++ (locGroup19 ++ (locGroup20 ++ (locGroup21 ++ (locGroup22 ++ (locGroup23 ++ (locGroup24 ++ (locGroup25 ++ (locGroup26 ++ (locGroup27 ++ (locGroup28 ++ (locGroup29 ++ (locGroup30 ++ (locGroup31 ++ (locGroup32))))))))))))))))))))))))))))))))
theorem same_batches : locations.map AddressedBatch.batch = batches := rfl
theorem same_release : locations.map AddressedBatch.release = Routing.addressed := rfl
theorem reached_archives : Reachable locations := appendReach reachedGroup0 (appendReach reachedGroup1 (appendReach reachedGroup2 (appendReach reachedGroup3 (appendReach reachedGroup4 (appendReach reachedGroup5 (appendReach reachedGroup6 (appendReach reachedGroup7 (appendReach reachedGroup8 (appendReach reachedGroup9 (appendReach reachedGroup10 (appendReach reachedGroup11 (appendReach reachedGroup12 (appendReach reachedGroup13 (appendReach reachedGroup14 (appendReach reachedGroup15 (appendReach reachedGroup16 (appendReach reachedGroup17 (appendReach reachedGroup18 (appendReach reachedGroup19 (appendReach reachedGroup20 (appendReach reachedGroup21 (appendReach reachedGroup22 (appendReach reachedGroup23 (appendReach reachedGroup24 (appendReach reachedGroup25 (appendReach reachedGroup26 (appendReach reachedGroup27 (appendReach reachedGroup28 (appendReach reachedGroup29 (appendReach reachedGroup30 (appendReach reachedGroup31 (reachedGroup32))))))))))))))))))))))))))))))))
theorem every_face_assignment (a : AddressedBatch) (mem : a ∈ locations) (i : Fin a.batch.block.size) (face : Routing.bytes a.batch.block.routes i 1 = 1) (A : Fin 54 → Fin 64) : ∃ j,j<a.batch.count ∧ matched A (a.batch.block.first+i.val) a.batch.addresses j := from_graph a (reached_archives _ mem) i face A
#print axioms every_face_assignment
end T20.FaceQueue
