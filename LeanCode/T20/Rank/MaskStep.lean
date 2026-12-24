import T20.Rank.MaskSound
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

theorem oct_x (p : Position) : octAxis (octOf p) 0 = p.x%2 := by
  simp [octAxis,octOf]
  omega
theorem oct_y (p : Position) : octAxis (octOf p) 1 = p.y%2 := by
  simp [octAxis,octOf]
  omega
theorem oct_z (p : Position) : octAxis (octOf p) 2 = p.z%2 := by
  simp [octAxis,octOf]
  omega

theorem refine_pos (x y z : ℕ) :
    nextPos (position (x/2) (y/2) (z/2)) (octOf (position x y z)) = position x y z := by
  simp only [nextPos,oct_x,oct_y,oct_z,position,Position.mk.injEq]
  omega

theorem refine_lane (x y z : ℕ) :
    parentLane (octOf (position x y z)) (number x y z) = number (x/2) (y/2) (z/2) := by
  rw [parentLane,oct_x,oct_y,oct_z]
  have size : (number x y z).val = 64*(x%8)+8*(y%8)+z%8 :=
    Nat.mod_eq_of_lt (by omega : 64*(x%8)+8*(y%8)+z%8 < 512)
  have X : (index (number x y z) 0).val=x%8 := by
    change (number x y z).val/64%8=x%8
    rw [size]
    omega
  have Y : (index (number x y z) 1).val=y%8 := by
    change (number x y z).val/8%8=y%8
    rw [size]
    omega
  have Z : (index (number x y z) 2).val=z%8 := by
    change (number x y z).val%8=z%8
    rw [size]
    omega
  rw [X,Y,Z]
  unfold number position
  apply congrArg (Fin.ofNat 512)
  simp only
  omega

#print axioms refine_lane
end
end T20.Rank.Traverse
