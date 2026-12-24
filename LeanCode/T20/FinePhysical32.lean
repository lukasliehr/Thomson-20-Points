import T20.FinePhysicalCells
import T20.Grid.Cell32Complete
namespace T20.FineCells
open AngleCells
noncomputable section
theorem regular32 : ∀ i : Fin 32, regular (box 8 i.val) := by unfold regular; decide +kernel

theorem physical32 (i j k : Fin 32) (active : 0 ≤ field 8 j.val k.val 0 (errs32 i.val))
    {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1) (a : Fin 3) :
    let M := FaceCell.mean (GridSupport.weight s t d) (fun p => (wordAt (m:=8) GridAngle.row32 i j k a p:ℝ))
    let θ := thetaAt (coord (box 8 i.val) s) (coord (box 8 j.val) t) (coord (box 8 k.val) d) a
    M-(cubeLoss 8 j.val k.val (errs32 i.val) false a:ℝ) ≤ (2^24:ℝ)*θ ∧
      (2^24:ℝ)*θ ≤ M+(cubeLoss 8 j.val k.val (errs32 i.val) true a:ℝ) :=
  angle_cell (m:=8) GridAngle.row32 regular32 GridAngle.complete32 (cut32 i j k) active hs ht hd a

theorem support32 (i j k : Fin 32) (nw : ¬weak 8 i.val j.val k.val)
    {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1)
    (feas : 0 ≤ GridSupport.support (Support8.q:ℝ) (coord (box 8 i.val) s) (coord (box 8 j.val) t) (coord (box 8 k.val) d)) :
    0 ≤ field 8 j.val k.val 0 (errs32 i.val) ∧
      0 ≤ FaceCell.mean (GridSupport.weight s t d) (fun p => (supAt (m:=8) GridAngle.row32 i j k p:ℝ))+
        (field 8 j.val k.val 0 (errs32 i.val):ℝ) :=
  support_cell (m:=8) GridAngle.row32 node32 (cell32 i j k) nw hs ht hd feas
#print axioms physical32
#print axioms support32
end
end T20.FineCells
