import T20.HullOrientedSides
import T20.HullRealization
namespace T20.CaseGeometry
open Finset
noncomputable section

structure TriangulatedHullData (m : ℕ) (Y : Config) : Prop where
  symmetric : ∀ i j, adjacent m i j = adjacent m j i
  loopless : ∀ i, adjacent m i i = false
  twoIncidences : ∀ i j, adjacent m i j = true → ((univ : Finset Label).filter fun k => triangle m i j k).card=2
  nonedgeHigh : ∀ i j, i≠j → adjacent m i j=false → 0.425 < product Y i j →
    ∃ x y, triangle m x y i ∧ triangle m x y j ∧ product Y x y < 0.425
  atMostOneWeak : ∀ i j k, triangle m i j k → ¬(product Y i j < 0.425 ∧ product Y i k < 0.425)
  angles : ∀ i, (∑ j, ∑ k, if j<k ∧ triangle m i j k then
    angle (product Y j k) (product Y i j) (product Y i k) else 0)=2*Real.pi


theorem Faceted.orientedHull {m Y} (A : Faceted Y) (hy : admissible Y)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,0.805 < inner ℝ n (Y i))
    (tri : faces m=A.tiles) (d : TriangulatedHullData m Y) : OrientedHull m Y := by
  refine ⟨d.symmetric,d.loopless,?_,?_,?_,d.twoIncidences,d.nonedgeHigh,d.atMostOneWeak,d.angles,?_⟩
  · rw [tri]
    exact A.boundary_tiles hy (by norm_num : (0:ℝ)≤0.805) cap
  · rw [tri]
    exact fun _ a _ b => A.tile_intersection hy (by norm_num : (0:ℝ)≤0.805) cap a b
  · rw [tri]; exact fun _ h => A.tile_plane cap h
  · intro i j k l kl f g
    have t := triangle_in_faces d.symmetric f
    have w := triangle_in_faces d.symmetric g
    rw [tri] at t w
    exact A.opposite_sides hy (by norm_num : (0:ℝ)≤0.805) cap t w f.1 f.2.2.1.symm f.2.1 g.2.2.1.symm g.2.1 kl
#print axioms Faceted.orientedHull
end
end T20.CaseGeometry
