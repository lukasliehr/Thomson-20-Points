import T20.CensusPosition
import T20.HullRelabel
import T20.HullCanonicalMesh
import T20.FiniteLedger
import T20.HullGlobalGeometry
import T20.Common.Three
import T20.HullDegreeBudget
import T20.V16.Physical
import T20.SpokeNineVerified
import T20.CaseAssembly
import T20.HullFirstFace
import T20.FaceSecondExcluded
import T20.FaceRouteLocal
import T20.FaceCertificate
import T20.FaceOriginalChecks
import T20.HullTerminalPrices
namespace T20
open CaseGeometry Hull20
noncomputable section

/-- Geometric construction on the configuration's own labels. No archive
permutation or split-generation result is an input to this construction. -/
structure GeometricAtlas (Y : Config) where
  facets : Faceted Y
  distanceThree : ∀ i j, i ≠ j → ¬ Pair.PackedEdge facets.mask i j → (¬∃ k,Pair.Shared facets.mask i j k) →
    product Y i j ≤ -(1/25)

theorem GeometricAtlas.census_cover {Y} (A : GeometricAtlas Y) (shell : ShellCertificates) (contacts : Counts.Remaining) (degree : V16.Estimates) (valence : ValenceComparisons) (allSplits : CensusExhausted)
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
  obtain ⟨r,σ,iso⟩ := position_of_atlas allSplits A.facets.atlas sphere pure connected total bounds budget
  have raw := mesh.realizes domains A.facets.maskFits hy hs hu
  obtain ⟨b,hb,i,hi⟩ := r
  refine ⟨σ,⟨b,hb,i,hi⟩,?_⟩
  exact raw.relabel (Pair.fits_at b hb i hi) A.facets.maskFits σ (fun i j => (iso i j).trans (A.facets.atlas_edges _ _))

structure GlobalProofs : Prop where
  shell : ShellCertificates
  ledger : FiniteLedger.Pending
  eightSpokes : Spoke.Tensors Spoke.eight 8 0.455 Spoke.eightCount Spoke.eightAngle
  atlas : ∀ Y : Config, admissible Y → stationary Y → lowEnergy Y → (∀ n : V, ‖n‖=1 → ∃ i,0.805 < inner ℝ n (Y i)) → Nonempty (GeometricAtlas Y)
  census : CensusExhausted
  face : ∃ S : FaceRoute.Sources, FaceRoute.OriginalPageChecks S
  terminal : TerminalPriceProofs

theorem showcase_of_global_proofs (h : GlobalProofs) : Conclusion := by
  apply showcase_of_outstanding
  refine ⟨?_,?_,h.terminal.toRemainder⟩
  · intro Y hy hs hu
    obtain ⟨A⟩ := h.atlas Y hy hs hu (h.shell.support hy hs hu)
    exact A.census_cover h.shell h.ledger.contacts h.ledger.degree (Spoke.valence ⟨h.eightSpokes,Spoke.tensorsNine⟩) h.census hy hs hu
  · intro r route Y hy hs geometry hu
    by_cases first : r.mask=FaceLeaf0.mask
    · rw [first] at geometry
      have excl := FaceLeaf0.excluded Y hy geometry
      exact (not_lt_of_ge hu) (by norm_num at excl ⊢; exact excl)
    · by_cases second : r.mask=FaceSecond.mask
      · rw [second] at geometry
        have excl := FaceSecond.excluded Y hy geometry
        exact (not_lt_of_ge hu) (by norm_num at excl ⊢; exact excl)
      · obtain ⟨S,verified⟩ := h.face
        exact FaceRoute.face_from_original_checks S verified r route first Y hy hs geometry hu
#print axioms GeometricAtlas.census_cover
#print axioms showcase_of_global_proofs
end
end T20
