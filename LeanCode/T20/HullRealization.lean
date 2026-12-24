import T20.HullOpposite
import T20.PairDomains
import T20.SepCap
import T20.GlobalCases
namespace T20.CaseGeometry
open Finset Pair.Geometry
open scoped RealInnerProductSpace
noncomputable section

/-- Labelled geometric facts before applying either the split census or its
pair, face and terminal records. The side test is the orientation on S². -/
structure OrientedHull (m : ℕ) (Y : Config) : Prop where
  symmetric : ∀ i j, adjacent m i j = adjacent m j i
  loopless : ∀ i, adjacent m i i = false
  boundary : frontier (convexHull ℝ (Set.range Y)) = ⋃ s ∈ faces m, geomCell Y s
  intersections : ∀ s ∈ faces m, ∀ t ∈ faces m, geomCell Y s ∩ geomCell Y t = geomCell Y (s ∩ t)
  support : ∀ s ∈ faces m, ∃ (n : V) (height : ℝ), ‖n‖=1 ∧ 0.805 < height ∧
    (∀ i ∈ s, inner ℝ n (Y i) = height) ∧ ∀ i, inner ℝ n (Y i) ≤ height
  twoIncidences : ∀ i j, adjacent m i j = true → ((univ : Finset Label).filter fun k => triangle m i j k).card = 2
  nonedgeHigh : ∀ i j, i ≠ j → adjacent m i j = false → 0.425 < product Y i j →
    ∃ x y, triangle m x y i ∧ triangle m x y j ∧ product Y x y < 0.425
  atMostOneWeak : ∀ i j k, triangle m i j k → ¬(product Y i j < 0.425 ∧ product Y i k < 0.425)
  angles : ∀ i, (∑ j,∑ k, if j<k ∧ triangle m i j k then
    angle (product Y j k) (product Y i j) (product Y i k) else 0) = 2*Real.pi
  orientation : ∀ i j k l, k ≠ l → triangle m i j k → triangle m i j l →
    PhysicalFace.oriented (Y i) (Y j) (Y k) * PhysicalFace.oriented (Y i) (Y j) (Y l) < 0

structure NonedgeBounds (m : ℕ) (Y : Config) : Prop where
  nonedge : ∀ i j, i ≠ j → ¬ Pair.PackedEdge m i j → product Y i j ≤ 89/200
  nonopposite : ∀ i j, i ≠ j → ¬ Pair.PackedEdge m i j → ¬ Pair.Opposite m i j → product Y i j ≤ 71/200
  threeCommon : ∀ i j, i ≠ j → ¬ Pair.PackedEdge m i j → 3 ≤ (sharedVertices m i j).card → product Y i j ≤ 73/200
  distanceThree : ∀ i j, i ≠ j → ¬ Pair.PackedEdge m i j → (¬∃ k,Pair.Shared m i j k) → product Y i j ≤ -(1/25)
  distanceFour : ∀ i j, i ≠ j → ¬ Pair.PackedEdge m i j → (¬∃ k,Pair.Shared m i j k) →
    ¬ Pair.ThreeStep m i j → product Y i j ≤ -(107/250)
  distanceFive : ∀ i j, i ≠ j → ¬ Pair.PackedEdge m i j → (¬∃ k,Pair.Shared m i j k) →
    ¬ Pair.ThreeStep m i j → ¬ Pair.FourStep m i j → product Y i j ≤ -(161/200)

theorem OrientedHull.strong {m Y} (h : OrientedHull m Y) (d : NonedgeBounds m Y)
    (hy : admissible Y) (hs : stationary Y) (hu : lowEnergy Y) : StrongDomains m Y := by
  have loop (i : Label) : ¬Pair.PackedEdge m i i := by
    change adjacent m i i≠true; rw [h.loopless]; decide
  refine ⟨loop,fun i j ij => by rw [show (389/500:ℝ)=0.778 by norm_num]; exact (Separation.cap0778 hy hs hu i j ij).le,?_,?_,d.nonedge,d.nonopposite,
    d.threeCommon,d.distanceThree,d.distanceFour,d.distanceFive⟩
  · intro i j ij
    have ht := h.twoIncidences i j ij
    obtain ⟨k,hk⟩ := card_pos.mp (ht ▸ (by decide : 0<2))
    have tri := (mem_filter.mp hk).2
    obtain ⟨n,s,hn,hgt,on,_⟩ := h.support _ (triangle_in_faces h.symmetric tri)
    have lower := edge_product_of_support hn (hy.2 i) (hy.2 j) (by norm_num : (0:ℝ)≤0.805)
      (hgt.trans_eq (on i (by simp)).symm) (hgt.trans_eq (on j (by simp)).symm)
    norm_num at lower ⊢
    exact lower.le
  · intro i k l kl ik il between
    have : triangle m i k l := ⟨fun e => loop _ (e ▸ ik),kl,fun e => loop _ (e ▸ il),ik,between,
      (h.symmetric _ _).trans il⟩
    rw [show (425/1000:ℝ)=0.425 by norm_num]
    rcases le_or_gt (0.425:ℝ) (product Y i k) with good|weak
    · exact Or.inl good
    · exact Or.inr (le_of_not_gt fun bad => h.atMostOneWeak _ _ _ this ⟨weak,bad⟩)

theorem OrientedHull.realizes {m Y} (h : OrientedHull m Y) (d : NonedgeBounds m Y)
    (fits : Pair.FitsRows m) (hy : admissible Y) (hs : stationary Y) (hu : lowEnergy Y) : Hull m Y := by
  refine ⟨h.symmetric,h.loopless,h.boundary,h.intersections,h.support,h.twoIncidences,h.nonedgeHigh,h.atMostOneWeak,
    ?_,h.angles,?_,?_⟩
  · exact fun _ _ _ tri => support_from_facets hy h.symmetric (fun f hf => by
      obtain ⟨n,s,hn,hg,on,_⟩ := h.support f hf; exact ⟨n,s,hn,hg,on⟩) tri
  · exact fun i j k l kl a b => opposite_from_facets hy h.symmetric h.support a b (h.orientation i j k l kl a b)
  · have bounds := domains_of_strong fits hy (h.strong d hy hs hu)
    intro i j ij
    simpa only [product,Harmonic.dot3_inner] using bounds i j ij
#print axioms OrientedHull.realizes
end
end T20.CaseGeometry
