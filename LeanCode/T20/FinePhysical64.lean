import T20.FinePhysicalCells
import T20.Grid.Cell64Complete
namespace T20.FineCells
open AngleCells
noncomputable section
theorem regular64 : ∀ i : Fin 64, regular (box 16 i.val) := by unfold regular; decide +kernel

theorem physical64 (i j k : Fin 64) (active : 0 ≤ field 16 j.val k.val 0 (errs64 i.val))
    {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1) (a : Fin 3) :
    let M := FaceCell.mean (GridSupport.weight s t d) (fun p => (wordAt (m:=16) GridAngle.row64 i j k a p:ℝ))
    let θ := thetaAt (coord (box 16 i.val) s) (coord (box 16 j.val) t) (coord (box 16 k.val) d) a
    M-(cubeLoss 16 j.val k.val (errs64 i.val) false a:ℝ) ≤ (2^24:ℝ)*θ ∧
      (2^24:ℝ)*θ ≤ M+(cubeLoss 16 j.val k.val (errs64 i.val) true a:ℝ) :=
  angle_cell (m:=16) GridAngle.row64 regular64 GridAngle.complete64 (cut64 i j k) active hs ht hd a

theorem support64 (i j k : Fin 64) (nw : ¬weak 16 i.val j.val k.val)
    {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1)
    (feas : 0 ≤ GridSupport.support (Support8.q:ℝ) (coord (box 16 i.val) s) (coord (box 16 j.val) t) (coord (box 16 k.val) d)) :
    0 ≤ field 16 j.val k.val 0 (errs64 i.val) ∧
      0 ≤ FaceCell.mean (GridSupport.weight s t d) (fun p => (supAt (m:=16) GridAngle.row64 i j k p:ℝ))+
        (field 16 j.val k.val 0 (errs64 i.val):ℝ) :=
  support_cell (m:=16) GridAngle.row64 node64 (cell64 i j k) nw hs ht hd feas
#print axioms physical64
#print axioms support64
end
end T20.FineCells
