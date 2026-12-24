import T20.HullGlobalAssembly
import T20.Independent12.SphereCensus

namespace T20
open CaseGeometry Hull20
noncomputable section
theorem GeometricAtlas.minimum_cover {Y} (A : GeometricAtlas Y) (shell : ShellCertificates) (contacts : Counts.Remaining) (degree : V16.Estimates) (valence : ValenceComparisons) (allSplits : SphereCensus)
    (hy : admissible Y) (hs : stationary Y) (hu : lowEnergy Y) :
    ∃ (σ : Equiv.Perm (Fin 20)) (r : CensusPosition), Hull r.mask (Y∘σ) := by
  have cap := shell.support hy hs hu
  have facial := A.facets.all_faces hy hs hu
  obtain ⟨sphere,pure,connected,total⟩ := A.facets.physical_sphere hy hs hu
  have incidence := contacts.incidence A.facets hy hs hu
  have mesh := A.facets.canonicalHull hy cap facial incidence
  have near : LocalDistances A.facets.mask Y := ⟨fun i j ij _ three =>
    Common.three_common A.facets hy hs hu cap i j ij three,A.distanceThree⟩
  have domains := A.facets.extend_bounds hy hs hu Valence.twoValid cap mesh (A.facets.near_of_local hy hs hu mesh near)
  have upper := A.facets.upper_degree hy hs hu domains valence
  have budget := budget_of_comparison A.facets hy hs hu upper (degree.budget A.facets hy hs hu upper mesh domains)
  have bounds (i) := And.intro (sphere.toRegular.degree i) (upper i)
  obtain ⟨r,σ,iso⟩ := position_of_sphere allSplits A.facets.atlas sphere pure connected total bounds budget
  have raw := mesh.realizes domains A.facets.maskFits hy hs hu
  obtain ⟨b,hb,i,hi⟩ := r
  refine ⟨σ,⟨b,hb,i,hi⟩,?_⟩
  exact raw.relabel (Pair.fits_at b hb i hi) A.facets.maskFits σ (fun i j => (iso i j).trans (A.facets.atlas_edges _ _))

#print axioms GeometricAtlas.minimum_cover
end
end T20
