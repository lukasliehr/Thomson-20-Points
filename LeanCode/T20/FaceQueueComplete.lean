import T20.Routing
import T20.FaceQueueReport00
import T20.FaceQueueReport01
import T20.FaceQueueReport02
import T20.FaceQueueReport03
import T20.FaceQueueReport04
import T20.FaceQueueReport05
import T20.FaceQueueReport06
import T20.FaceQueueReport07
import T20.FaceQueueReport08
import T20.FaceQueueReport09
import T20.FaceQueueReport10
import T20.FaceQueueReport11
import T20.FaceQueueReport12
import T20.FaceQueueReport13
import T20.FaceQueueReport14
import T20.FaceQueueReport15
import T20.FaceQueueReport16
import T20.FaceQueueReport17
import T20.FaceQueueReport18
import T20.FaceQueueReport19
import T20.FaceQueueReport20
import T20.FaceQueueReport21
import T20.FaceQueueReport22
import T20.FaceQueueReport23
import T20.FaceQueueReport24
import T20.FaceQueueReport25
import T20.FaceQueueReport26
import T20.FaceQueueReport27
import T20.FaceQueueReport28
import T20.FaceQueueReport29
import T20.FaceQueueReport30
import T20.FaceQueueReport31
import T20.FaceQueueReport32
namespace T20.FaceQueue
set_option maxRecDepth 100000
noncomputable def batches : List Batch := group0 ++ (group1 ++ (group2 ++ (group3 ++ (group4 ++ (group5 ++ (group6 ++ (group7 ++ (group8 ++ (group9 ++ (group10 ++ (group11 ++ (group12 ++ (group13 ++ (group14 ++ (group15 ++ (group16 ++ (group17 ++ (group18 ++ (group19 ++ (group20 ++ (group21 ++ (group22 ++ (group23 ++ (group24 ++ (group25 ++ (group26 ++ (group27 ++ (group28 ++ (group29 ++ (group30 ++ (group31 ++ (group32))))))))))))))))))))))))))))))))
theorem routing_archive : batches.map Batch.block = Routing.archive := rfl
theorem total : (batches.map Batch.count).sum = 12199 := by decide +kernel
theorem all_books : AllVerified batches := append groupOk0 (append groupOk1 (append groupOk2 (append groupOk3 (append groupOk4 (append groupOk5 (append groupOk6 (append groupOk7 (append groupOk8 (append groupOk9 (append groupOk10 (append groupOk11 (append groupOk12 (append groupOk13 (append groupOk14 (append groupOk15 (append groupOk16 (append groupOk17 (append groupOk18 (append groupOk19 (append groupOk20 (append groupOk21 (append groupOk22 (append groupOk23 (append groupOk24 (append groupOk25 (append groupOk26 (append groupOk27 (append groupOk28 (append groupOk29 (append groupOk30 (append groupOk31 (groupOk32))))))))))))))))))))))))))))))))
#print axioms all_books
end T20.FaceQueue
