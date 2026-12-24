import T20.Contact.Common
import T20.Contact.Budget
import T20.Contact.CountProofH1
import T20.Contact.CountProofH3
import T20.Contact.FullTree
import T20.GeometryCrossGramSSD
import T20.GeometryCrossIdentitySSD
import T20.GeometryCrossGramSXX
import T20.GeometryCrossIdentitySXX
import T20.GeometryCrossGramDXX
import T20.GeometryCrossIdentityDXX
namespace T20.Counts
open CaseGeometry Bern.FaceH425PT0
noncomputable section

structure Remaining : Prop where
  xxy : Crossing.SlackOK .XXY
  yyy : Crossing.SlackOK .YYY
  zero : Bern.Sorted.SafeOn small Bern.Sorted.origin lo aux
  two : Code.sorted dataH false true true

theorem Remaining.marked (h : Remaining) : Crossing.ExcludeMarked := by
  apply Crossing.excluded
  intro e
  cases e
  · exact Crossing.Code.verified .SSD (by decide : 0 < T20.Bern.CrossSSD.scale)
      Crossing.Code.identitySSD T20.Bern.CrossSSD.gram_valid
  · exact Crossing.Code.verified .SXX (by decide : 0 < T20.Bern.CrossSXX.scale)
      Crossing.Code.identitySXX T20.Bern.CrossSXX.gram_valid
  · exact Crossing.Code.verified .DXX (by decide : 0 < T20.Bern.CrossDXX.scale)
      Crossing.Code.identityDXX T20.Bern.CrossDXX.gram_valid
  · exact h.xxy
  · exact h.yyy

theorem Remaining.checked (h : Remaining) : dataH.Checked :=
  Code.combine (Code.sorted_of_check Code.chartH Code.bh cone_ok (sign_of_ordered_tree h.zero)
    Code.matchedH0) Code.provenH1 h.two Code.provenH3

theorem Remaining.incidence (h : Remaining) {Y : Config} (F : Faceted Y)
    (hy : admissible Y) (hs : stationary Y) (hu : energy Y ≤ 150.881568334) : MeshEstimates F := by
  have sep : Cap Y := fun i j ne => (Separation.cap0778 hy hs hu i j ne).le
  have comparison := contact_comparison hy hs sep hu (common_limit hy hs hu sep h.marked) h.checked
  exact Contact.incidence F hy hs hu h.marked comparison
#print axioms Remaining.marked
#print axioms Remaining.incidence
end
end T20.Counts
