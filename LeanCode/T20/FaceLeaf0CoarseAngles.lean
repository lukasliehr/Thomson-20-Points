import T20.FaceLeaf0CoarseModel
import T20.FaceLeaf0Cyclic
namespace T20.FaceLeaf0
open CaseGeometry
noncomputable section
theorem coarse_angles {Y : Config} (h : Hull mask Y) (f : Facet) (x y z : Fin 8) (atC : located h f = coarseCube x y z) (a : Axis) :
    let d := components f (located h f)
    FaceCell.mean (massAt h f) (fun i => (d.theta i a:ℝ))-(d.pos a:ℝ) ≤ θ Y f a ∧
    θ Y f a ≤ FaceCell.mean (massAt h f) (fun i => (d.theta i a:ℝ))+(d.neg a:ℝ) := by
  have ac := (coarse_support h f x y z atC).1
  rw [atC,(coarseWord x y z).1] at ac
  have p := AngleCells.allPhysical8 x y z (located_lerp h f 0).1 (located_lerp h f 1).1 (located_lerp h f 2).1 ac a
  have vx : AngleCells.val8 x (abc h f 0) = productAt Y f 0 := coarseVal h f x y z atC 0
  have vy : AngleCells.val8 y (abc h f 1) = productAt Y f 1 := coarseVal h f x y z atC 1
  have vz : AngleCells.val8 z (abc h f 2) = productAt Y f 2 := coarseVal h f x y z atC 2
  dsimp only at p ⊢
  change _ ≤ (2:ℝ)^24*AngleCells.thetaAt (AngleCells.val8 x (abc h f 0)) (AngleCells.val8 y (abc h f 1)) (AngleCells.val8 z (abc h f 2)) a ∧
    (2:ℝ)^24*AngleCells.thetaAt (AngleCells.val8 x (abc h f 0)) (AngleCells.val8 y (abc h f 1)) (AngleCells.val8 z (abc h f 2)) a ≤ _ at p
  rw [vx,vy,vz,theta_at] at p
  rw [atC]
  simpa only [components,θ,(coarseWord x y z).2.2.1,(coarseWord x y z).2.2.2 a |>.1,(coarseWord x y z).2.2.2 a |>.2,massAt,abc] using p
#print axioms coarse_angles
end
end T20.FaceLeaf0
