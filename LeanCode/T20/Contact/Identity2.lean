import T20.Contact.CountBind
import T20.GeometryFaceH425PT2Data00

namespace T20.Counts.Code
open T20.Bern.FaceH425PT2
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

theorem matchedH2 : bindOK (expr dataH mh false true true) box T20.Bern.FaceH425PT2.slack scale = true := by
  decide +kernel

#print axioms matchedH2
end T20.Counts.Code
