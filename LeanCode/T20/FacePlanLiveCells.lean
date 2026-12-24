import T20.FacePlanData
import T20.FaceTileSourceRows
import T20.FaceEnum
namespace T20.FacePlan
open FaceTile
noncomputable section
def liveTest (l : Layer) (d : Nat) (p : Position) :=
  CAP.frcN (positiveBits d p) fun flags =>
    FaceEnum.all (fun row : Fin 64 => CAP.frcN (errRow l p row) fun x =>
      FaceEnum.all (fun z : Bin => flags.testBit (8*row.val+z.val) == decide (0≤FacePilot.signed x 32 (19*z.val))))
private theorem frcE {α} (x : Nat) (f : Nat → α) : CAP.frcN x f=f x := rfl
theorem source_live {l d t} (pass : liveTest l d t=true) (j : Lane) :
    (positiveBits d t).testBit j.val = decide (0≤readE l t j 0) := by
  let r : Fin 64 := ⟨j.val/8,by omega⟩
  let z : Bin := ⟨j.val%8,by omega⟩
  have ij : lane r z=j := Fin.ext (by dsimp [lane,r,z];omega)
  simp only [liveTest,frcE,FaceEnum.all_spec,beq_iff_eq] at pass
  have h := pass r z
  have eq := err_row_eq l t r z (0:Fin 19)
  simp only [ij,Fin.val_zero,Nat.add_zero] at eq
  rw [eq,show 8*r.val+z.val = j.val from congrArg Fin.val ij] at h
  exact h
#print axioms source_live
end
end T20.FacePlan
