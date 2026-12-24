import T20.Independent12.EightDomains

namespace T20.Spoke.EightAssembly
open Bern.Spoke.Eight CaseGeometry
noncomputable section

/-- The polynomial of the separated box debits 5 / (10000 * 20).
The blended debit applies to the income, after summing all 28 selected pairs. -/
theorem correctCredit :
    unitCredit 8 eightCount eightAngle ≤
      (((-5163141709295901):ℤ):ℝ)/((985162418487296000:ℕ):ℝ) := by
  norm_num [unitCredit, eightCount, eightAngle, Nat.choose]

theorem originalConsecutive (u v w : ℝ) (hu : Interval 0.2736 0.778 u)
    (hv : Interval 0.2736 0.778 v) (hw : Interval (-1) 0.778 w)
    (feas : Feasible u v w) (supp : 8=8 → 0 ≤ supportPoly w v u 0.798) :
    unitCredit 8 eightCount eightAngle - (eightCount + eightAngle * angle w u v) ≤
    eight.slack 2 0 0 u v w := by
  simpa only [angleEq, show eight.d = 8 by rfl] using
    Render.consecutive fits (by decide : 0<76965813944320000000000)
      spend gramEight verified chargeEight cosEight u v w hu hv hw feas supp

#print axioms correctCredit
#print axioms originalConsecutive
end
end T20.Spoke.EightAssembly
