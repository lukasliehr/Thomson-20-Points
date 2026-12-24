import T20.V16.FaceCheck
import T20.GeometryHullDegreeGramT3

namespace T20.V16.Code
open T20.Bern.HullDegreeT3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false

theorem matchedH3 : bindOK target box T20.Bern.HullDegreeT3.slack scale = true :=
  signed_bind (by decide +kernel)

theorem actual_face : FaceEstimate :=
  face_of_cert cone_ok certified matchedH3
#print axioms actual_face
end T20.V16.Code
