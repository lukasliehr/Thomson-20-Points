import T20.SpokeSelection
import T20.SpokeEightCurves
import T20.SpokeNineCurves
namespace T20.Spoke

structure TensorComparisons : Prop where
  eightCases : Tensors eight 8 0.455 eightCount eightAngle
  nineCases : Tensors nine 9 0.465 nineCount nineAngle

theorem valence (h : TensorComparisons) : CaseGeometry.ValenceComparisons :=
  valence_of_checks
    ⟨h.eightCases,⟨EightCurves.inverse,EightCurves.radial⟩,by norm_num [eightAngle]⟩
    ⟨h.nineCases,⟨NineCurves.inverse,NineCurves.radial⟩,by norm_num [nineAngle]⟩
#print axioms valence
end T20.Spoke
