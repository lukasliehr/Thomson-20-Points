import T20.GeometryPoleStrongT3Data06
namespace T20.Bern.PoleStrongT3
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false
theorem dominance₂ : dominates box cfg (rootX box negDet) aux = true := by decide +kernel
end T20.Bern.PoleStrongT3
