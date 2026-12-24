import T20.Rank.MaskComplete
import T20.Rank.BulkLinesComplete
import T20.Rank.WalkComplete
import T20.Rank.Accepted0000to0005
import T20.Rank.Accepted0005to0014
import T20.Rank.Accepted0014to0038
import T20.Rank.Accepted0038to0050
import T20.Rank.Accepted0050to0055
import T20.Rank.Accepted0055to0059
import T20.Rank.Accepted0059to0060
import T20.Rank.Accepted0060to0071
import T20.Rank.Accepted0071to0079
import T20.Rank.Accepted0079to0095
import T20.Rank.Accepted0095to0105
import T20.Rank.Accepted0105to0114
import T20.Rank.Accepted0114to0130
import T20.Rank.Accepted0130to0138
import T20.Rank.Accepted0138to0139
import T20.Rank.Accepted0139to0155
import T20.Rank.Accepted0155to0171
import T20.Rank.Accepted0171to0187
import T20.Rank.Accepted0187to0203
import T20.Rank.Accepted0203to0219
import T20.Rank.Accepted0219to0235
import T20.Rank.Accepted0235to0251
import T20.Rank.Accepted0251to0267
import T20.Rank.Accepted0267to0283
import T20.Rank.Accepted0283to0299
import T20.Rank.Accepted0299to0304
import T20.Rank.Accepted0304to0320
import T20.Rank.Accepted0320to0336
import T20.Rank.Accepted0336to0352
import T20.Rank.Accepted0352to0368
import T20.Rank.Accepted0368to0384
import T20.Rank.Accepted0384to0400
import T20.Rank.Accepted0400to0416
import T20.Rank.Accepted0416to0432
import T20.Rank.Accepted0432to0448
import T20.Rank.Accepted0448to0464
import T20.Rank.Accepted0464to0480
import T20.Rank.Accepted0480to0496
import T20.Rank.Accepted0496to0512
import T20.Rank.Accepted0512to0528
import T20.Rank.Accepted0528to0544
import T20.Rank.Accepted0544to0560
import T20.Rank.Accepted0560to0576
import T20.Rank.Accepted0576to0592
import T20.Rank.Accepted0592to0608
import T20.Rank.Accepted0608to0624
import T20.Rank.Accepted0624to0640
import T20.Rank.Accepted0640to0656
import T20.Rank.Accepted0656to0672
import T20.Rank.Accepted0672to0688
import T20.Rank.Accepted0688to0704
import T20.Rank.Accepted0704to0720
import T20.Rank.Accepted0720to0736
import T20.Rank.Accepted0736to0752
import T20.Rank.Accepted0752to0768
import T20.Rank.Accepted0768to0784
import T20.Rank.Accepted0784to0800
import T20.Rank.Accepted0800to0816
import T20.Rank.Accepted0816to0832
import T20.Rank.Accepted0832to0848
import T20.Rank.Accepted0848to0864
import T20.Rank.Accepted0864to0880
import T20.Rank.Accepted0880to0896
import T20.Rank.Accepted0896to0912
import T20.Rank.Accepted0912to0928
import T20.Rank.Accepted0928to0944
import T20.Rank.Accepted0944to0960
import T20.Rank.Accepted0960to0976
import T20.Rank.Accepted0976to0992
import T20.Rank.Accepted0992to1008
import T20.Rank.Accepted1008to1024
import T20.Rank.Accepted1024to1040
import T20.Rank.Accepted1040to1056
import T20.Rank.Accepted1056to1072
import T20.Rank.Accepted1072to1088
import T20.Rank.Accepted1088to1104
import T20.Rank.Accepted1104to1120
import T20.Rank.Accepted1120to1136
import T20.Rank.Accepted1136to1152
import T20.Rank.Accepted1152to1168
import T20.Rank.Accepted1168to1169

namespace T20.Rank.Traverse
open T20.Rank.Bulk
set_option maxHeartbeats 0
set_option maxRecDepth 130000
set_option Elab.async false

theorem crossed : Covers 0 1169 := prefix1169
theorem priced : records 0 1169 := (join (join (join (join (join (join joined0to5 joined5to14) (join joined14to38 (join joined38to50 joined50to55))) (join (join joined55to59 joined59to60) (join joined60to71 (join joined71to79 joined79to95)))) (join (join (join joined95to105 joined105to114) (join joined114to130 (join joined130to138 joined138to139))) (join (join joined139to155 joined155to171) (join joined171to187 (join joined187to203 joined203to219))))) (join (join (join (join joined219to235 joined235to251) (join joined251to267 (join joined267to283 joined283to299))) (join (join joined299to304 joined304to320) (join joined320to336 (join joined336to352 joined352to368)))) (join (join (join joined368to384 joined384to400) (join joined400to416 (join joined416to432 joined432to448))) (join (join joined448to464 joined464to480) (join joined480to496 (join joined496to512 joined512to528)))))) (join (join (join (join (join joined528to544 joined544to560) (join joined560to576 (join joined576to592 joined592to608))) (join (join joined608to624 joined624to640) (join joined640to656 (join joined656to672 joined672to688)))) (join (join (join joined688to704 joined704to720) (join joined720to736 (join joined736to752 joined752to768))) (join (join joined768to784 joined784to800) (join joined800to816 (join joined816to832 joined832to848))))) (join (join (join (join joined848to864 joined864to880) (join joined880to896 (join joined896to912 joined912to928))) (join (join joined928to944 joined944to960) (join joined960to976 (join joined976to992 joined992to1008)))) (join (join (join joined1008to1024 joined1024to1040) (join joined1040to1056 (join joined1056to1072 joined1072to1088))) (join (join joined1088to1104 (join joined1104to1120 joined1120to1136)) (join joined1136to1152 (join joined1152to1168 joined1168to1169)))))))
def remainingStart : ℕ := 1169
structure Outstanding : Prop where
  remainingFaces : ∀ r : Tile.R, remainingStart ≤ r.val →
    smallSheet r (catalog r) ∧ ∃ book, lastSheet book r (catalog r)

theorem Outstanding.records (h : Outstanding) : records remainingStart 1169 := by
  intro r hr _
  obtain ⟨lo,book,hi⟩ := h.remainingFaces r hr
  exact ⟨catalog r,route_covered r,lo,book,hi⟩

theorem reduce (h : Outstanding) : ∀ r, RecordGoal r :=
  all_paid crossed (join priced h.records)
#print axioms reduce
end T20.Rank.Traverse
