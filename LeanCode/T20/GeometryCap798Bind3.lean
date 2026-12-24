import T20.GeometryDummyRender
import T20.GeometryDummyData
import T20.GeometryCap798Domain3
namespace T20.Dummy
open T20.Bern.PoleCapT3
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false
theorem id798_3 : Render.test cap798 1 1 1 2048 box T20.Bern.PoleCapT3.slack scale = true := by decide +kernel
theorem physical798_3 : cap798.Checked 1 1 1 := Render.sound cap798 fits798 id798_3 sphere_valid
#print axioms physical798_3
end T20.Dummy
