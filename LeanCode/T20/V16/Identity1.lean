import T20.V16.Signed
import T20.V16.CountBind
import T20.GeometryHullDegreeT1Data00
namespace T20.V16.Code
open T20.Bern.HullDegreeT1
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

theorem matchedH1 : bindOK (expr dataH mh false false true) box T20.Bern.HullDegreeT1.slack scale = true := signed_bind (by decide +kernel)

#print axioms matchedH1
end T20.V16.Code
