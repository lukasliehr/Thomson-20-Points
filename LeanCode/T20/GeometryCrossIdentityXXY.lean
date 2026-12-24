import T20.GeometryOuterCrossCircuit
import T20.GeometryCrossXXYData00
namespace T20.Crossing.Code
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
open T20.Bern.CrossXXY
theorem identityXXY : (triple .XXY).agreesR box T20.Bern.CrossXXY.slack T20.Bern.CrossXXY.scale = true :=
  by decide +kernel
#print axioms identityXXY
end T20.Crossing.Code
