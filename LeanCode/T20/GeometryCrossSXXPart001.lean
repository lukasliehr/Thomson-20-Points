import T20.GeometryCrossSXXPart001S00
namespace T20.Bern.CrossSXX
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

theorem node11 : Safe small (child small 1 1 (child small 0 1 lo)) (child small 1 1 (child small 0 1 aux)) :=
  split_safe small cap.pre 2 _ _ node110 node111

theorem node1 : Safe small (child small 0 1 lo) (child small 0 1 aux) :=
  split_safe small cap.pre 1 _ _ node10 node11

theorem node : Safe small lo aux :=
  split_safe small cap.pre 0 _ _ node0 node1

end T20.Bern.CrossSXX
