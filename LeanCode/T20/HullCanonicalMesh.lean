import T20.HullEmbeddedAtlas
import T20.HullPhysicalAngles
namespace T20.CaseGeometry
open Finset
noncomputable section
structure MeshEstimates {Y : Config} (A : Faceted Y) : Prop where
  nonedgeHigh : ∀ i j, i≠j → adjacent A.mask i j=false → 0.425 < product Y i j →
    ∃ x y, triangle A.mask x y i ∧ triangle A.mask x y j ∧ product Y x y < 0.425
  atMostOneWeak : ∀ i j k, triangle A.mask i j k → ¬(product Y i j < 0.425 ∧ product Y i k < 0.425)


theorem Faceted.canonicalHull {Y} (A : Faceted Y) (hy : admissible Y)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,0.805 < inner ℝ n (Y i)) (facial : faces A.mask ⊆ A.tiles)
    (d : MeshEstimates A) : OrientedHull A.mask Y :=
  A.orientedHull hy cap (A.face_eq facial)
    ⟨A.mask_sym,A.mask_loop,A.two_incident hy (by norm_num : (0:ℝ)≤0.805) cap facial,
      d.nonedgeHigh,d.atMostOneWeak,A.angle_sum hy (by norm_num : (0:ℝ)≤0.805) cap facial⟩
#print axioms Faceted.canonicalHull
end
end T20.CaseGeometry
