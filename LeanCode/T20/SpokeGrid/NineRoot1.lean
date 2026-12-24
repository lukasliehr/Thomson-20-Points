import T20.SpokeGrid.NineInput1
import T20.RoutingInput
namespace T20.Bern.Spoke.Nine
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false
theorem root1 : rootOk box gram=true := by decide +kernel
end T20.Bern.Spoke.Nine
