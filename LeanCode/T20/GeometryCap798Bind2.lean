import T20.GeometryDummyRender
import T20.GeometryDummyData
import T20.GeometryCap798Domain2
namespace T20.Dummy
open T20.Bern.PoleCapT2
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false
theorem id798_2 : Render.test cap798 2 1 1 2048 box T20.Bern.PoleCapT2.slack scale = true := by decide +kernel
theorem physical798_2 : cap798.Checked 2 1 1 := Render.sound cap798 fits798 id798_2 sphere_valid
#print axioms physical798_2
end T20.Dummy
