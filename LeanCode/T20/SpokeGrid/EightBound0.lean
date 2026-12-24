import T20.SpokeGrid.EightRoot0
import T20.RoutingInput
namespace T20.Bern.Spoke.Eight
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false
theorem data0 : Input box cfg power score := ⟨root0,by decide +kernel⟩
end T20.Bern.Spoke.Eight
