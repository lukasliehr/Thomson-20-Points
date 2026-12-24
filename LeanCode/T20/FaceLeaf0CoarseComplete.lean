import T20.FaceLeaf0CoarseEnclosure
import T20.DihedralCuts8
namespace T20.FaceLeaf0
open CaseGeometry
noncomputable section
private theorem coarse_rep (b : Cube) (h : b.fine = false) : ∃ x y z,b = coarseCube x y z := by
  rcases b with ⟨fine,x,y,z⟩
  change fine=false at h
  subst fine
  exact ⟨x,y,z,rfl⟩

theorem coarse_enclosed {Y : Config} (h : Hull mask Y) (f : Facet) (hc : (located h f).fine=false) :
    Enclosed Y h f := by
  obtain ⟨x,y,z,hz⟩ := coarse_rep _ hc
  exact coarse_enclosed_of h f x y z hz (Dihedral.all_cuts8 x y z)

theorem exclude_of_fine (Y : Config) (hy : admissible Y) (h : Hull mask Y)
    (fine : ∀ f, (located h f).fine=true → Enclosed Y h f) : (150881568334:ℝ)/10^9 < energy Y := by
  apply exclude_of_enclosed Y hy h
  intro f
  cases he : (located h f).fine with
  | false => exact coarse_enclosed h f he
  | true => exact fine f he
#print axioms exclude_of_fine
end
end T20.FaceLeaf0
