import T20.SpokeGrid.EightBound2
import T20.SpokeCorrection
namespace T20.Spoke
open Bern.Spoke.Eight Render
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false

theorem chargeEight : Render.bind box power scale 1792
    (expr eight 2 0 0 spokeSpan spokeSpan farSpan (7554572324585560214679) 76965813944320000000000-adjustment eight.d)=true := by decide +kernel
#print axioms chargeEight
end T20.Spoke
