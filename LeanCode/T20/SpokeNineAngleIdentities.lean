import T20.SpokeGrid.NineBound2
import T20.SpokeCorrection
namespace T20.Spoke
open Bern.Spoke.Nine Render
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false

theorem gramNine : Bern.SpokeCone.ConeOK box gram scale spokeSpan spokeSpan farSpan := by
  unfold Bern.SpokeCone.ConeOK;decide +kernel
theorem cosNine : Render.bind box major scale 1536 cosineExpr = true := by decide +kernel
#print axioms cosNine
end T20.Spoke
