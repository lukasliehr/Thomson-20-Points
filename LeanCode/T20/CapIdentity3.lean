import T20.CapSigned
import T20.GeometryDummyData
import T20.GeometryPoleStrongT3Data00

namespace T20.Dummy
open T20.Bern.PoleStrongT3
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false

theorem checked805_3 : Render.test cap805 1 1 1 1024 box T20.Bern.PoleStrongT3.slack scale = true :=
  Render.test_of_signed (by decide +kernel)
#print axioms checked805_3
end T20.Dummy
