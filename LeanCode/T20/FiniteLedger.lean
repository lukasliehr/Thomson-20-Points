import T20.Contact.Verified
import T20.Contact.Identity2
import T20.GeometryFaceH425PT2Data01
import T20.GeometryCrossGramXXY
import T20.GeometryCrossIdentityXXY
import T20.GeometryCrossIdentityYYY
import T20.GeometryCrossYYYData01
import T20.V16.CountProofH3
import T20.V16.FullTree
import T20.V16.Identity1
import T20.V16.Identity2
import T20.GeometryHullDegreeT1Data01
import T20.GeometryHullDegreeT2Data01

namespace T20.FiniteLedger
open Bern
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 0

structure Pending : Prop where
  crossing : Bern.Sign CrossYYY.box CrossYYY.slack CrossYYY.negDet
  countZero : Bern.Sorted.SafeOn FaceH425PT0.small Bern.Sorted.origin FaceH425PT0.lo FaceH425PT0.aux
  countTwo : Bern.Sign FaceH425PT2.box FaceH425PT2.slack FaceH425PT2.negDet
  degreeZero : Bern.Sorted.SafeOn HullDegreeT0.small Bern.Sorted.origin HullDegreeT0.lo HullDegreeT0.aux
  degreeOne : V16.Sign HullDegreeT1.box HullDegreeT1.slack HullDegreeT1.negDet
  degreeTwo : V16.Sign HullDegreeT2.box HullDegreeT2.slack HullDegreeT2.negDet

private theorem coneY : Bern.ConeOK CrossYYY.box CrossYYY.negDet CrossYYY.scale
    ⟨-1000,778⟩ ⟨-1000,778⟩ ⟨-1000,778⟩ := by unfold Bern.ConeOK;decide +kernel
private theorem coneC : Bern.ConeOK FaceH425PT2.box FaceH425PT2.negDet FaceH425PT2.scale
    (Counts.span false) (Counts.span true) (Counts.span true) := by unfold Bern.ConeOK;decide +kernel
private theorem cone1 : V16.ConeOK HullDegreeT1.box HullDegreeT1.negDet HullDegreeT1.scale
    (V16.span false) (V16.span false) (V16.span true) := by unfold V16.ConeOK;decide +kernel
private theorem cone2 : V16.ConeOK HullDegreeT2.box HullDegreeT2.negDet HullDegreeT2.scale
    (V16.span false) (V16.span true) (V16.span true) := by unfold V16.ConeOK;decide +kernel

theorem Pending.contacts (h : Pending) : Counts.Remaining where
  xxy := Crossing.Code.verified .XXY (by decide : 0<CrossXXY.scale)
    Crossing.Code.identityXXY CrossXXY.gram_valid
  yyy := Crossing.Code.verified .YYY (by decide : 0<CrossYYY.scale)
    Crossing.Code.identityYYY (Bern.Sign.on_gram h.crossing coneY)
  zero := h.countZero
  two := Counts.Code.sorted_of_check Counts.Code.chartH Counts.Code.bh coneC h.countTwo Counts.Code.matchedH2

theorem Pending.degree (h : Pending) : V16.Estimates where
  zero := V16.Code.sorted_of_check V16.Code.chartH V16.Code.bh HullDegreeT0.cone_ok
    (HullDegreeT0.sign_of_ordered_tree h.degreeZero) V16.Code.matchedH0
  one := V16.Code.sorted_of_check V16.Code.chartH V16.Code.bh cone1 h.degreeOne V16.Code.matchedH1
  two := V16.Code.sorted_of_check V16.Code.chartH V16.Code.bh cone2 h.degreeTwo V16.Code.matchedH2
  face := V16.Code.actual_face
#print axioms Pending.contacts
#print axioms Pending.degree
end
end T20.FiniteLedger
