import T20.SpokeGrid.EightBound2
import T20.SpokeCorrection
namespace T20.Spoke
open Bern.Spoke.Eight Render
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false

theorem gramEight : Bern.SpokeCone.ConeOK box gram scale spokeSpan spokeSpan farSpan := by
  unfold Bern.SpokeCone.ConeOK;decide +kernel
theorem cosEight : Render.bind box major scale 1536 cosineExpr = true := by decide +kernel
#print axioms cosEight
end T20.Spoke
