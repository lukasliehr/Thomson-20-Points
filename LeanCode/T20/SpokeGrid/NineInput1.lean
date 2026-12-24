import T20.SpokeGrid.NineBound0
import T20.RoutingInput
namespace T20.Bern.Spoke.Nine
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false
noncomputable def gram : ℕ := fileSlice% "work/angle-probe/nine.power1.bin" 0 2375000
noncomputable def side : ℕ := fileSlice% "work/angle-probe/nine.control1.bin" 0 750000
end T20.Bern.Spoke.Nine
