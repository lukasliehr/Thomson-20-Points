import T20.FaceWideLinear
namespace T20.FaceWide.Algebra
open FaceTile Finset
noncomputable section
set_option maxRecDepth 512
def repeatFor (w v : Nat) := CAP.frcN (v+(v <<< w)) fun a =>
  CAP.frcN (a+(a <<< (2*w))) fun b => b+(b <<< (4*w))
def repeated := repeatFor step
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
private theorem doubled (w n v : Nat) :
    CAP.packSum w (n+n) (fun _ => v)=CAP.packSum w n (fun _ => v)+(CAP.packSum w n (fun _ => v) <<< (w*n)) := by
  unfold CAP.packSum
  rw [sum_range_add,Nat.shiftLeft_eq,sum_mul]
  congr 1
  apply sum_congr rfl;intro i _
  dsimp only
  rw [Nat.mul_add,pow_add,Nat.mul_assoc,Nat.mul_comm (2^(w*n)) (2^(w*i))]
private theorem repeat_for_pack (w v : Nat) : repeatFor w v=CAP.packSum w 8 (fun _ => v) := by
  have once : CAP.packSum w 1 (fun _ => v)=v := by simp [CAP.packSum]
  have twice := doubled w 1 v
  have four := doubled w 2 v
  have eight := doubled w 4 v
  change CAP.packSum w 2 _ = _ at twice
  change CAP.packSum w 4 _ = _ at four
  change CAP.packSum w 8 _ = _ at eight
  rw [eight,four,twice,once]
  simp only [repeatFor,frcE,Nat.one_mul,Nat.mul_comm w]
theorem repeat_pack (v : Nat) : repeated v=CAP.packSum step 8 (fun _ => v) := repeat_for_pack step v
end
end T20.FaceWide.Algebra
