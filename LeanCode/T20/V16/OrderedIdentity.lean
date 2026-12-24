import T20.V16.Signed
import T20.V16.SortedSign
import T20.GeometryHullDegreeT0Data01
namespace T20.Bern.HullDegreeT0
set_option maxHeartbeats 0
set_option maxRecDepth 70000
theorem cone_ok : V16.ConeOK box negDet scale ⟨-10000,4550⟩ ⟨-10000,4550⟩ ⟨-10000,4550⟩ := by unfold V16.ConeOK; decide +kernel
end T20.Bern.HullDegreeT0
namespace T20.V16.Code
open T20.Bern.HullDegreeT0
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem matchedH0 : bindOK (expr dataH mh false false false) box T20.Bern.HullDegreeT0.slack scale = true := signed_bind (by decide +kernel)
#print axioms matchedH0
end T20.V16.Code
