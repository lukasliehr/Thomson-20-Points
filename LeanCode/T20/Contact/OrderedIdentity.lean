import T20.Contact.SortedSign
import T20.GeometryFaceH425PT0Data01
namespace T20.Bern.FaceH425PT0
set_option maxHeartbeats 0
set_option maxRecDepth 70000
theorem cone_ok : ConeOK box negDet scale ⟨-1000,425⟩ ⟨-1000,425⟩ ⟨-1000,425⟩ := by unfold ConeOK; decide +kernel
end T20.Bern.FaceH425PT0
namespace T20.Counts.Code
open T20.Bern.FaceH425PT0
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem matchedH0 : bindOK (expr dataH mh false false false) box T20.Bern.FaceH425PT0.slack scale = true := by decide +kernel
#print axioms matchedH0
end T20.Counts.Code
