import T20.GeometryPoleStrongT2Part006S12Cut2
namespace T20.Bern.PoleStrongT2
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

theorem node0011101101 : Safe small (child small 0 1 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 lo)))))))))) (child small 0 1 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 aux)))))))))) :=
  split_safe small cap.pre 1 _ _ node00111011010 node00111011011

theorem node001110110 : Safe small (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 lo))))))))) (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 aux))))))))) :=
  split_safe small cap.pre 0 _ _ node0011101100 node0011101101


end T20.Bern.PoleStrongT2
