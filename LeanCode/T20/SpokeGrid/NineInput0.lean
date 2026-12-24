import T20.SpokeGrid.NineParams
import T20.RoutingInput
namespace T20.Bern.Spoke.Nine
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false
noncomputable def power : ℕ := fileSlice% "work/angle-probe/nine.power0.bin" 0 2375000
noncomputable def score : ℕ := fileSlice% "work/angle-probe/nine.control0.bin" 0 750000
end T20.Bern.Spoke.Nine
