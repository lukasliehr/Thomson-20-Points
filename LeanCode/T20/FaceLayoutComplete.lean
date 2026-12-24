import T20.FaceLayoutGroup00
import T20.FaceLayoutGroup01
import T20.FaceLayoutGroup02
import T20.FaceLayoutGroup03
import T20.FaceLayoutGroup04
import T20.FaceLayoutGroup05
import T20.FaceLayoutGroup06
import T20.FaceLayoutGroup07
import T20.FaceLayoutGroup08
import T20.FaceLayoutGroup09
import T20.FaceLayoutGroup10
import T20.FaceLayoutGroup11
import T20.FaceLayoutGroup12
import T20.FaceLayoutGroup13
import T20.FaceLayoutGroup14
import T20.FaceLayoutGroup15
import T20.FaceLayoutGroup16
import T20.FaceLayoutGroup17
import T20.FaceLayoutGroup18
import T20.FaceLayoutGroup19
import T20.FaceLayoutGroup20
import T20.FaceLayoutGroup21
import T20.FaceLayoutGroup22
import T20.FaceLayoutGroup23
import T20.FaceLayoutGroup24
import T20.FaceLayoutGroup25
import T20.FaceLayoutGroup26
import T20.FaceLayoutGroup27
import T20.FaceLayoutGroup28
import T20.FaceLayoutGroup29
import T20.FaceLayoutGroup30
import T20.FaceLayoutGroup31
import T20.FaceLayoutGroup32
namespace T20.FaceRoute
set_option maxRecDepth 200000
set_option maxHeartbeats 0
noncomputable def fullArchive : List Part := segments0 ++ (segments1 ++ (segments2 ++ (segments3 ++ (segments4 ++ (segments5 ++ (segments6 ++ (segments7 ++ (segments8 ++ (segments9 ++ (segments10 ++ (segments11 ++ (segments12 ++ (segments13 ++ (segments14 ++ (segments15 ++ (segments16 ++ (segments17 ++ (segments18 ++ (segments19 ++ (segments20 ++ (segments21 ++ (segments22 ++ (segments23 ++ (segments24 ++ (segments25 ++ (segments26 ++ (segments27 ++ (segments28 ++ (segments29 ++ (segments30 ++ (segments31 ++ (segments32))))))))))))))))))))))))))))))))
theorem original_layout : ArchiveLayout fullArchive := ⟨rfl,everyAppend aligned0 (everyAppend aligned1 (everyAppend aligned2 (everyAppend aligned3 (everyAppend aligned4 (everyAppend aligned5 (everyAppend aligned6 (everyAppend aligned7 (everyAppend aligned8 (everyAppend aligned9 (everyAppend aligned10 (everyAppend aligned11 (everyAppend aligned12 (everyAppend aligned13 (everyAppend aligned14 (everyAppend aligned15 (everyAppend aligned16 (everyAppend aligned17 (everyAppend aligned18 (everyAppend aligned19 (everyAppend aligned20 (everyAppend aligned21 (everyAppend aligned22 (everyAppend aligned23 (everyAppend aligned24 (everyAppend aligned25 (everyAppend aligned26 (everyAppend aligned27 (everyAppend aligned28 (everyAppend aligned29 (everyAppend aligned30 (everyAppend aligned31 (aligned32))))))))))))))))))))))))))))))))⟩
theorem face_from_original_pages (S : Sources) (h : AllPageChecks S fullArchive) : ∀ r : CensusPosition,r.route=1 → r.mask≠FaceLeaf0.mask → ∀ Y : Config,admissible Y → stationary Y → CaseGeometry.Hull r.mask Y → lowEnergy Y → False := routed_from_layout S fullArchive original_layout h
#print axioms face_from_original_pages
end T20.FaceRoute
