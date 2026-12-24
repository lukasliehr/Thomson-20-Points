import T20.Contact.CountBind
import T20.GeometryFaceGramH425PT1

namespace T20.Counts.Code
open T20.Bern.FaceH425PT1
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

theorem matchedH1 : bindOK (expr dataH mh false false true) box T20.Bern.FaceH425PT1.slack scale = true := by
  decide +kernel

theorem provenH1 : sorted dataH false false true :=
  sorted_of_check chartH bh cone_ok certified matchedH1

end T20.Counts.Code

#print axioms T20.Counts.Code.provenH1
