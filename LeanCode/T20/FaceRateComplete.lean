import T20.FaceQueueComplete
import T20.FaceRateGroup00
import T20.FaceRateGroup01
import T20.FaceRateGroup02
import T20.FaceRateGroup03
import T20.FaceRateGroup04
import T20.FaceRateGroup05
import T20.FaceRateGroup06
import T20.FaceRateGroup07
import T20.FaceRateGroup08
import T20.FaceRateGroup09
import T20.FaceRateGroup10
import T20.FaceRateGroup11
import T20.FaceRateGroup12
import T20.FaceRateGroup13
import T20.FaceRateGroup14
import T20.FaceRateGroup15
import T20.FaceRateGroup16
import T20.FaceRateGroup17
import T20.FaceRateGroup18
import T20.FaceRateGroup19
import T20.FaceRateGroup20
import T20.FaceRateGroup21
import T20.FaceRateGroup22
import T20.FaceRateGroup23
import T20.FaceRateGroup24
import T20.FaceRateGroup25
import T20.FaceRateGroup26
import T20.FaceRateGroup27
import T20.FaceRateGroup28
import T20.FaceRateGroup29
import T20.FaceRateGroup30
import T20.FaceRateGroup31
import T20.FaceRateGroup32
namespace T20.FaceRate
set_option maxRecDepth 200000
noncomputable def families : List Family := famGroup0 ++ (famGroup1 ++ (famGroup2 ++ (famGroup3 ++ (famGroup4 ++ (famGroup5 ++ (famGroup6 ++ (famGroup7 ++ (famGroup8 ++ (famGroup9 ++ (famGroup10 ++ (famGroup11 ++ (famGroup12 ++ (famGroup13 ++ (famGroup14 ++ (famGroup15 ++ (famGroup16 ++ (famGroup17 ++ (famGroup18 ++ (famGroup19 ++ (famGroup20 ++ (famGroup21 ++ (famGroup22 ++ (famGroup23 ++ (famGroup24 ++ (famGroup25 ++ (famGroup26 ++ (famGroup27 ++ (famGroup28 ++ (famGroup29 ++ (famGroup30 ++ (famGroup31 ++ (famGroup32))))))))))))))))))))))))))))))))
theorem same_ledgers : families.map Family.book = FaceQueue.batches := rfl
theorem all_shapes : CheckedList families := familyAppend okGroup0 (familyAppend okGroup1 (familyAppend okGroup2 (familyAppend okGroup3 (familyAppend okGroup4 (familyAppend okGroup5 (familyAppend okGroup6 (familyAppend okGroup7 (familyAppend okGroup8 (familyAppend okGroup9 (familyAppend okGroup10 (familyAppend okGroup11 (familyAppend okGroup12 (familyAppend okGroup13 (familyAppend okGroup14 (familyAppend okGroup15 (familyAppend okGroup16 (familyAppend okGroup17 (familyAppend okGroup18 (familyAppend okGroup19 (familyAppend okGroup20 (familyAppend okGroup21 (familyAppend okGroup22 (familyAppend okGroup23 (familyAppend okGroup24 (familyAppend okGroup25 (familyAppend okGroup26 (familyAppend okGroup27 (familyAppend okGroup28 (familyAppend okGroup29 (familyAppend okGroup30 (familyAppend okGroup31 (okGroup32))))))))))))))))))))))))))))))))
#print axioms all_shapes
end T20.FaceRate
