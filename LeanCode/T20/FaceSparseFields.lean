import T20.FaceBankCheck
import T20.FaceRouteNumerical
namespace T20.FaceSparse
open FaceTile FaceRoute FaceBinning
noncomputable section
private theorem frcE {α} (n : Nat) (f : Nat → α) : CAP.frcN n f=f n := rfl
theorem lines_checked (p : Page) (i : Nat) (v : Level) (ok : FaceBanks.perLeaf p i v=true) (depth : v.val≤FacePlan.depthFor (seed p i).grid)
    (f : Fin 36) : lineCheck (seed p i) (leafLines p i) f v=true := by
  have size : ∀ v : Level,(8 <<< v.val)=4*sub v := by decide +kernel
  simp only [FaceBanks.perLeaf,if_neg (not_lt.mpr depth),frcE,FaceEnum.all_spec] at ok
  have result := ok f
  change FaceBanks.perFace (seed p i) (leafLines p i) f v=true at result
  simpa only [FaceBanks.perFace,lineCheck,FaceBanks.test_eq,FaceTile.freeze_eq,FaceEnum.all_spec,size,
    show FaceBanks.bank v=layerBank v by fin_cases v <;> rfl] using result
#print axioms lines_checked
end
end T20.FaceSparse
