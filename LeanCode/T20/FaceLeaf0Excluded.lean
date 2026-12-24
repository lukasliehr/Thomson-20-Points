import T20.FaceLeaf0FinalCut
import T20.DihedralInterior16
namespace T20.FaceLeaf0
open CaseGeometry
noncomputable section
private theorem dihedral_at {Y : Config} (h : Hull mask Y) (f : Facet) (x y z : Fin 16) (atC : located h f = fineCube x y z)
    (ac : 0 ≤ rawSupport (cSlab (located h f)) (ci (located h f))) (k : Fin 12) :
    let d := components f (located h f)
    χ Y f k ≤ FaceCell.mean (massAt h f) (fun i => (d.cosine i k:ℝ))+(d.dihed k:ℝ) := by
  let a := Fin.ofNat 3 (k.val/4)
  let e := Fin.ofNat 4 (k.val%4)
  rw [atC,(fineFields x y z 0 0 0).1] at ac
  have p := Dihedral.physical16 x y z ac a e (located_lerp h f 0).1 (located_lerp h f 1).1 (located_lerp h f 2).1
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

private theorem source_errors : ∀ x : Fin 16, FineCells.errors16 x = FacePilot16.Data.err x := by decide +kernel
theorem fine_enclosed {Y : Config} (h : Hull mask Y) (f : Facet) (x y z : Fin 16) (atC : located h f = fineCube x y z) : Enclosed Y h f := by
  have cut := FineCells.cell16 x y z
  have ang := FineCells.cut16 x y z
  rw [source_errors] at cut ang
  have s := fine_support_of h f x y z atC agreement16 FineCells.node16 cut
  have a := fine_angles_of h f x y z atC agreement16 _ ang s.1
  exact ⟨s.1,s.2,fun j => (a j).1,fun j => (a j).2,dihedral_at h f x y z atC s.1⟩

/-- Census row zero has no admissible realization with the required spherical hull geometry
and energy at most the certified ceiling. -/
theorem excluded (Y : Config) (hy : admissible Y) (h : Hull mask Y) : (150881568334:ℝ)/10^9 < energy Y := by
  apply exclude_of_fine Y hy h
  intro f hf
  have rep (b : Cube) (hb : b.fine=true) : ∃ x y z,b=fineCube x y z := by
    rcases b with ⟨fine,x,y,z⟩
    change fine=true at hb
    subst fine
    exact ⟨x,y,z,rfl⟩
  obtain ⟨x,y,z,eq⟩ := rep _ hf
  exact fine_enclosed h f x y z eq
#print axioms excluded
end
end T20.FaceLeaf0
