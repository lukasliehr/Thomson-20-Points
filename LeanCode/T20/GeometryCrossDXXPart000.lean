import T20.GeometryCrossDXXPart000S04
namespace T20.Bern.CrossDXX
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

theorem node : Safe small lo aux :=
  split_safe small cap.pre 0 _ _ node0 node1

end T20.Bern.CrossDXX
