import T20.SpokeNineT0
import T20.SpokeNineT1
import T20.SpokeNineT2
import T20.SpokeNineT3
import T20.SpokeGrid.NineAll
import T20.SpokeNineAngleIdentities
import T20.SpokeNineChargeIdentity
namespace T20.Spoke
open Bern.Spoke.Nine Render
set_option maxHeartbeats 1500000
theorem tensorsNine : Tensors nine 9 0.465 nineCount nineAngle := by
  have fits : Render.Fits nine := by constructor <;> decide +kernel
  have offset : unitCredit nine.d nineCount ((mu:ℝ)/2^48)-nineCount ≤ (((53954699329851389):ℤ):ℝ)/((351843720888320000:ℕ):ℝ) := by
    rw [show nine.d=9 by rfl]
    norm_num [unitCredit,nineCount,mu,Nat.choose]
  have actual := Render.consecutive fits (by decide : 0 < 351843720888320000) offset gramNine verified chargeNine cosNine
  rw [show (mu:ℝ)/2^48=nineAngle by norm_num [mu,nineAngle]] at actual
  constructor
  · exact actual
  · intro u v w hu hv hw h
    apply checkedNine0 u v w _ _ _ h <;> unfold Interval at * <;> constructor <;> linarith
  · intro u v w hu hv hw h
    apply checkedNine1 u v w _ _ _ h <;> unfold Interval at * <;> constructor <;> linarith
  · intro u v w hu hv hw h
    apply checkedNine2 u v w _ _ _ h <;> unfold Interval at * <;> constructor <;> linarith
  · intro u v w hu hv hw h
    apply checkedNine3 u v w _ _ _ h <;> unfold Interval at * <;> constructor <;> linarith
#print axioms tensorsNine
end T20.Spoke
