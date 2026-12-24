import T20.SpokeGrid.EightBound0
import T20.RoutingInput
namespace T20.Bern.Spoke.Eight
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false
noncomputable def gram : ℕ := fileSlice% "work/angle-probe/eight.power1.bin" 0 2625000
noncomputable def side : ℕ := fileSlice% "work/angle-probe/eight.control1.bin" 0 750000
end T20.Bern.Spoke.Eight
