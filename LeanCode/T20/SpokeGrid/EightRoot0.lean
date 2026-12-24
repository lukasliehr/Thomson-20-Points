import T20.SpokeGrid.EightInput0
import T20.RoutingInput
namespace T20.Bern.Spoke.Eight
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false
theorem root0 : rootOk box power=true := by decide +kernel
end T20.Bern.Spoke.Eight
