import T20.GeometryOuterCrossCircuit
import T20.GeometryCrossSXXData00
namespace T20.Crossing.Code
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
open T20.Bern.CrossSXX
theorem identitySXX : (triple .SXX).agreesR box T20.Bern.CrossSXX.slack T20.Bern.CrossSXX.scale = true :=
  by decide +kernel
#print axioms identitySXX
end T20.Crossing.Code
