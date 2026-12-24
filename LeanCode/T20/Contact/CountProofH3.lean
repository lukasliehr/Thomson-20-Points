import T20.Contact.CountBind
import T20.GeometryFaceGramH425PT3

namespace T20.Counts.Code
open T20.Bern.FaceH425PT3
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

theorem matchedH3 : bindOK (expr dataH mh true true true) box T20.Bern.FaceH425PT3.slack scale = true := by
  decide +kernel

theorem provenH3 : sorted dataH true true true :=
  sorted_of_check chartH bh cone_ok certified matchedH3

end T20.Counts.Code

#print axioms T20.Counts.Code.provenH3
