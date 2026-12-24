import T20.Independent12.EightOriginalPrice
import T20.GeometryFanEightT0Data01
import T20.Independent12.EightCoefficient1
import T20.Independent12.EightCoefficient2
import T20.Independent12.EightCoefficient3
import T20.GeometryFanEightT1Gram
import T20.GeometryFanEightT2Gram
import T20.GeometryFanEightT3Gram
import T20.SpokeNineVerified

namespace T20.Spoke.EightAssembly
open Bern
noncomputable section

abbrev LastGram : Prop :=
  SpokeCone.GramValid FanEightT0.box FanEightT0.slack ⟨2736,7780⟩ ⟨2736,7780⟩ ⟨-10000,4550⟩

abbrev LastIdentity : Prop :=
  Render.check eight 2 0 0 ⟨2736,7780⟩ ⟨2736,7780⟩ ⟨-10000,4550⟩
    (-5163141709295901) 985162418487296000 1536 FanEightT0.box FanEightT0.slack FanEightT0.scale = true

theorem withLastBox (identity : LastIdentity) (h : LastGram) :
    Tensors eight 8 0.455 eightCount eightAngle where
  consecutive := originalConsecutive
  separated u v w hu hv hw ok := correctCredit.trans
    (Render.sound _ fits (by decide) identity h (by decide) (by decide) (by decide)
      u v w (side hu) (side hv) (apart hw) ok)
  mixed u v w hu hv hw ok := le_trans (by norm_num : 0 ≤ (((349):ℤ):ℝ)/((175921860444160000:ℕ):ℝ))
    (Render.sound _ fits (by decide) sourceEight1 FanEightT1.gram_valid
      (by decide) (by decide) (by decide) u v w (side hu) (apart hv) (far hw) ok)
  outside u v w hu hv hw ok := le_trans (by norm_num : 0 ≤ (((349):ℤ):ℝ)/((109951162777600000:ℕ):ℝ))
    (Render.sound _ fits (by decide) sourceEight2 FanEightT2.gram_valid
      (by decide) (by decide) (by decide) u v w (apart hu) (apart hv) (far hw) ok)
  ordinary u v w hu hv hw ok := le_trans (by norm_num : 0 ≤ (((200087):ℤ):ℝ)/((170468282770391040000:ℕ):ℝ))
    (Render.sound _ fits (by decide) sourceEight3 FanEightT3.gram_valid
      (by decide) (by decide) (by decide) u v w (far hu) (far hv) (far hw) ok)

#print axioms withLastBox
end
end T20.Spoke.EightAssembly
