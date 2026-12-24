import T20.FaceLeaf0FineModel
import T20.FaceLeaf0FineAgreement
namespace T20.FaceLeaf0
open CaseGeometry
noncomputable section
theorem fine_dihedral_of {Y : Config} (h : Hull mask Y) (f : Facet) (x y z : Fin 16) (atC : located h f = fineCube x y z)
    (ac : 0 ≤ rawSupport (cSlab (located h f)) (ci (located h f))) (cut : Dihedral.check16 x y z)
    (vert : ∀ i j k, Dihedral.verifyNode16 i j k) (k : Fin 12) :
    let d := components f (located h f)
    χ Y f k ≤ FaceCell.mean (massAt h f) (fun i => (d.cosine i k:ℝ))+(d.dihed k:ℝ) := by
  let a := Fin.ofNat 3 (k.val/4)
  let e := Fin.ofNat 4 (k.val%4)
  rw [atC,(fineFields x y z 0 0 0).1] at ac
  have p := Dihedral.physical16_from x y z cut vert ac a e (located_lerp h f 0).1 (located_lerp h f 1).1 (located_lerp h f 2).1
  have vx : Dihedral.at16 x (abc h f 0) = productAt Y f 0 := fineVal h f x y z atC 0
  have vy : Dihedral.at16 y (abc h f 1) = productAt Y f 1 := fineVal h f x y z atC 1
  have vz : Dihedral.at16 z (abc h f 2) = productAt Y f 2 := fineVal h f x y z atC 2
  change 2^24*Dihedral.rotatedVal a (2*e.val+1) (Dihedral.at16 x (abc h f 0)) (Dihedral.at16 y (abc h f 1)) (Dihedral.at16 z (abc h f 2)) ≤ _ at p
  rw [vx,vy,vz,show (2:ℝ)^24*Dihedral.rotatedVal a (2*e.val+1) (productAt Y f 0) (productAt Y f 1) (productAt Y f 2) = χ Y f k from cyclic_weighted Y f k] at p
  dsimp only
  rw [atC]
  have cn (i : Corner) := (fineFields x y z i 0 k).2.2.2.1
  have er := (fineFields x y z 0 0 k).2.2.2.2.2.2
  simpa only [components,cn,er,massAt,abc,a,e] using p

theorem fine_enclosed_of {Y : Config} (h : Hull mask Y) (f : Facet) (x y z : Fin 16) (atC : located h f = fineCube x y z)
    (nodes : ∀ i j k : Fin 17, FineCells.supportNode 4 i j k (GridAngle.row16 i j.val))
    (sc : FineCells.supportCell 4 x y z (FacePilot16.Data.err x)) (inv : Nat)
    (ang : FineCells.angular 4 x y z (FacePilot16.Data.err x) inv) (dihed : Dihedral.check16 x y z)
    (vert : ∀ i j k, Dihedral.verifyNode16 i j k) : Enclosed Y h f := by
  have s := fine_support_of h f x y z atC agreement16 nodes sc
  have a := fine_angles_of h f x y z atC agreement16 inv ang s.1
  exact ⟨s.1,s.2,fun j => (a j).1,fun j => (a j).2,fine_dihedral_of h f x y z atC s.1 dihed vert⟩
#print axioms fine_enclosed_of
end
end T20.FaceLeaf0
