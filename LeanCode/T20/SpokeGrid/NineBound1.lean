import T20.SpokeGrid.NineRoot1
import T20.RoutingInput
namespace T20.Bern.Spoke.Nine
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false
theorem data1 : Input box cfg gram side := ⟨root1,by decide +kernel⟩
end T20.Bern.Spoke.Nine
