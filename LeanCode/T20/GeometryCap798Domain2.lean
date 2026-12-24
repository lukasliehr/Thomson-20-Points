import T20.GeometryPoleCapT2
import T20.GeometryPoleSphere
namespace T20.Bern.PoleCapT2
set_option maxHeartbeats 0
set_option maxRecDepth 60000
theorem sphere_cone : ConeOK box negDet scale ⟨-1000,798⟩ ⟨-1000,798⟩ ⟨-1000,778⟩ := by unfold ConeOK; decide +kernel
theorem sphere_valid : SphereValid box slack ⟨-1000,798⟩ ⟨-1000,798⟩ ⟨-1000,778⟩ := Sign.on_sphere certified sphere_cone
end T20.Bern.PoleCapT2
