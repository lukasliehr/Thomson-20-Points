import T20.SpokeGrid.EightParams
import T20.RoutingInput
namespace T20.Bern.Spoke.Eight
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false
noncomputable def power : ℕ := fileSlice% "work/angle-probe/eight.power0.bin" 0 2625000
noncomputable def score : ℕ := fileSlice% "work/angle-probe/eight.control0.bin" 0 750000
end T20.Bern.Spoke.Eight
