import T20.FinePhysicalCells
import T20.Grid.Cell16Complete
namespace T20.FineCells
open AngleCells
noncomputable section
theorem regular16 : ∀ i : Fin 16, regular (box 4 i.val) := by unfold regular; decide +kernel

theorem physical16 (i j k : Fin 16) (active : 0 ≤ field 4 j.val k.val 0 (errors16 i))
    {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1) (a : Fin 3) :
    let M := FaceCell.mean (GridSupport.weight s t d) (fun p => (wordAt (m:=4) GridAngle.row16 i j k a p:ℝ))
    let θ := thetaAt (coord (box 4 i.val) s) (coord (box 4 j.val) t) (coord (box 4 k.val) d) a
    M-(cubeLoss 4 j.val k.val (errors16 i) false a:ℝ) ≤ (2^24:ℝ)*θ ∧
      (2^24:ℝ)*θ ≤ M+(cubeLoss 4 j.val k.val (errors16 i) true a:ℝ) :=
  angle_cell (m:=4) GridAngle.row16 regular16 GridAngle.complete16 (cut16 i j k) active hs ht hd a

theorem support16 (i j k : Fin 16) (nw : ¬weak 4 i.val j.val k.val)
    {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1)
    (feas : 0 ≤ GridSupport.support (Support8.q:ℝ) (coord (box 4 i.val) s) (coord (box 4 j.val) t) (coord (box 4 k.val) d)) :
    0 ≤ field 4 j.val k.val 0 (errors16 i) ∧
      0 ≤ FaceCell.mean (GridSupport.weight s t d) (fun p => (supAt (m:=4) GridAngle.row16 i j k p:ℝ))+
        (field 4 j.val k.val 0 (errors16 i):ℝ) :=
  support_cell (m:=4) GridAngle.row16 node16 (cell16 i j k) nw hs ht hd feas
#print axioms physical16
#print axioms support16
end
end T20.FineCells
