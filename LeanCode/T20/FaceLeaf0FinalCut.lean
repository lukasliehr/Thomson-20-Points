import T20.FaceLeaf0FineEnclosure
import T20.Grid.Cell16Complete
import T20.DihedralNodes16
namespace T20.FaceLeaf0
open CaseGeometry
noncomputable section
private theorem errors : ∀ x : Fin 16, FineCells.errors16 x = FacePilot16.Data.err x := by decide +kernel
private theorem fine_rep (b : Cube) (h : b.fine = true) : ∃ x y z,b = fineCube x y z := by
  rcases b with ⟨fine,x,y,z⟩
  change fine=true at h
  subst fine
  exact ⟨x,y,z,rfl⟩

theorem exclude_of_dihedral16 (Y : Config) (hy : admissible Y) (h : Hull mask Y) (cuts : ∀ x y z, Dihedral.check16 x y z) : (150881568334:ℝ)/10^9 < energy Y := by
  apply exclude_of_fine Y hy h
  intro f hf
  obtain ⟨x,y,z,hz⟩ := fine_rep _ hf
  apply fine_enclosed_of h f x y z hz FineCells.node16 _ (FineCells.inv16 x) _ (cuts x y z) Dihedral.vertices16
  · simpa only [errors x] using FineCells.cell16 x y z
  · simpa only [errors x] using FineCells.cut16 x y z
#print axioms exclude_of_dihedral16
end
end T20.FaceLeaf0
