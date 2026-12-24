import T20.SpokeGrid.NineBound2
import T20.SpokeCorrection
namespace T20.Spoke
open Bern.Spoke.Nine Render
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false

theorem chargeNine : Render.bind box power scale 1792
    (expr nine 2 0 0 spokeSpan spokeSpan farSpan (53954699329851389) 351843720888320000-adjustment nine.d)=true := by decide +kernel
#print axioms chargeNine
end T20.Spoke
