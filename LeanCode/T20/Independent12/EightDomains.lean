import T20.SpokeEightAngleIdentities
import T20.SpokeEightChargeIdentity
import T20.SpokeGrid.EightAll

namespace T20.Spoke.EightAssembly
open Bern.Spoke.Eight
noncomputable section

theorem fits : Render.Fits eight := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem side {u : ℝ} (h : Interval 0.2736 0.778 u) :
    (⟨2736,7780⟩ : Bern.Span).contains (10*u) := by
  norm_num [Interval, Bern.Span.contains] at *
  constructor <;> linarith [h.1, h.2]

theorem far {u : ℝ} (h : Interval (-1) 0.778 u) :
    (⟨-10000,7780⟩ : Bern.Span).contains (10*u) := by
  norm_num [Interval, Bern.Span.contains] at *
  constructor <;> linarith [h.1, h.2]

theorem apart {u : ℝ} (h : Interval (-1) 0.455 u) :
    (⟨-10000,4550⟩ : Bern.Span).contains (10*u) := by
  norm_num [Interval, Bern.Span.contains] at *
  constructor <;> linarith [h.1, h.2]

theorem angleEq : (mu:ℝ) / 2^48 = eightAngle := by norm_num [mu,eightAngle]
theorem spend : unitCredit 8 eightCount ((mu:ℝ)/2^48)-eightCount ≤
    (((7554572324585560214679):ℤ):ℝ)/((76965813944320000000000:ℕ):ℝ) := by
  norm_num [unitCredit,eightCount,mu,Nat.choose]

#print axioms spend
end
end T20.Spoke.EightAssembly
