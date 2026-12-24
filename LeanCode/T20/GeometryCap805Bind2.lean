import T20.GeometryDummyRender
import T20.CapIdentity2
import T20.GeometryCap805Domain2
namespace T20.Dummy
open T20.Bern.PoleStrongT2
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false
theorem id805_2 : Render.test cap805 2 1 1 1024 box T20.Bern.PoleStrongT2.slack scale = true := checked805_2
theorem physical805_2 : cap805.Checked 2 1 1 := Render.sound cap805 fits805 id805_2 sphere_valid
#print axioms physical805_2
end T20.Dummy
