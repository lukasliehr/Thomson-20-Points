import T20.GeometryCap805Bind2
import T20.CapIdentity3
import T20.GeometryPoleStrongT3Data01
import T20.HullGlobalGeometry

namespace T20.Dummy
open Bern Bern.PoleStrongT3
set_option maxRecDepth 65000
set_option maxHeartbeats 0

abbrev LastCapSign := Bern.Sign box PoleStrongT3.slack negDet

theorem ordinaryCone : ConeOK box negDet scale ⟨-1000,778⟩ ⟨-1000,778⟩ ⟨-1000,778⟩ := by
  unfold ConeOK
  decide +kernel

theorem shell_of_sign (h : LastCapSign) : ShellCertificates :=
  ⟨physical805_2, Render.sound cap805 fits805 checked805_3 (Sign.on_sphere h ordinaryCone)⟩

#print axioms shell_of_sign
end T20.Dummy
