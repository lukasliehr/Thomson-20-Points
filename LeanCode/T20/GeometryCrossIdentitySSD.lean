import T20.GeometryOuterCrossCircuit
import T20.GeometryCrossSSDData00
namespace T20.Crossing.Code
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
open T20.Bern.CrossSSD
theorem identitySSD : (triple .SSD).agreesR box T20.Bern.CrossSSD.slack T20.Bern.CrossSSD.scale = true :=
  by decide +kernel
#print axioms identitySSD
end T20.Crossing.Code
