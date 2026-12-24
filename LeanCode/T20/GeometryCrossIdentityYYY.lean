import T20.GeometryOuterCrossCircuit
import T20.GeometryCrossYYYData00
namespace T20.Crossing.Code
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
open T20.Bern.CrossYYY
theorem identityYYY : (triple .YYY).agreesR box T20.Bern.CrossYYY.slack T20.Bern.CrossYYY.scale = true :=
  by decide +kernel
#print axioms identityYYY
end T20.Crossing.Code
