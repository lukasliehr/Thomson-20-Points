import T20.V16.Signed
import T20.V16.CountBind
import T20.GeometryHullDegreeT2Data00
namespace T20.V16.Code
open T20.Bern.HullDegreeT2
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

theorem matchedH2 : bindOK (expr dataH mh false true true) box T20.Bern.HullDegreeT2.slack scale = true := signed_bind (by decide +kernel)

#print axioms matchedH2
end T20.V16.Code
