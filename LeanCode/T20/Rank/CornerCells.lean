import T20.Rank.Visited
import T20.RankGrid.CubeBank
namespace T20.RankAngles
open T20.FineCells AngleCells CertRange Interpolation
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

theorem banks_agree (i : Fin 128) :
    rawCubeBanks[i.val]! = actualErrors i ∧ visitBanks[i.val]! = cellFlags i := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

def AngularChecks : Prop :=
  ∀ i j k : Fin 128, (visitBanks[i.val]!).testBit (8*(128*j.val+k.val))=true →
    angular 32 i.val j.val k.val (rawCubeBanks[i.val]!) (invCubeBanks[i.val]!)

theorem visited_angles (all : AngularChecks) {i j k : Fin 128} (h : Reached i j k) :
    angular 32 i.val j.val k.val (actualErrors i) (invCubeBanks[i.val]!) := by
  rw [←(banks_agree i).1]
  apply all
  rw [(banks_agree i).2,mul_comm 128]
  exact h

theorem supported_angles (all : AngularChecks) {i j k : Fin 128} (hit : Reached i j k)
    (nw : ¬weak 32 i.val j.val k.val) {s t d : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1)
    (feas : 0 ≤ GridSupport.support (Support8.q:ℝ) (coord (box 32 i.val) s)
      (coord (box 32 j.val) t) (coord (box 32 k.val) d)) :
    let w := GridSupport.weight s t d
    let e := field 32 j.val k.val 0 (actualErrors i)
    0 ≤ e ∧ 0 ≤ FaceCell.mean w (fun p => (supAt (m:=32) nodeRows i j k p:ℝ)) + (e:ℝ) ∧
    ∀ a : Fin 3,
      let M := FaceCell.mean w (fun p => (wordAt (m:=32) nodeRows i j k a p:ℝ))
      let θ := thetaAt (coord (box 32 i.val) s) (coord (box 32 j.val) t) (coord (box 32 k.val) d) a
      M-(cubeLoss 32 j.val k.val (actualErrors i) false a:ℝ) ≤ (2^24:ℝ)*θ ∧
        (2^24:ℝ)*θ ≤ M+(cubeLoss 32 j.val k.val (actualErrors i) true a:ℝ) := by
  have v := available hit
  have supp := selected_support (m:=32) nodeRows v.1 (usedSupportCell i j k hit) nw hs ht hd feas
  exact ⟨supp.1,supp.2,selected_angle (m:=32) nodeRows valid128 (v.2 supp.1)
    (visited_angles all hit) supp.1 hs ht hd⟩

#print axioms supported_angles
end
end T20.RankAngles
