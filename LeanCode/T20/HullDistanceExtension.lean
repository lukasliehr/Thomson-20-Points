import T20.HullTwoRays
import T20.HullShortNonedge
namespace T20.CaseGeometry
open GeometryDistance Pair.Geometry
open scoped RealInnerProductSpace
noncomputable section

/-- Local geometric estimates left after the two-ray iteration. -/
structure NearBounds (m : ℕ) (Y : Config) : Prop where
  nonopposite : ∀ i j, i ≠ j → ¬ Pair.PackedEdge m i j → ¬ Pair.Opposite m i j → product Y i j ≤ 71/200
  threeCommon : ∀ i j, i ≠ j → ¬ Pair.PackedEdge m i j → 3 ≤ (sharedVertices m i j).card → product Y i j ≤ 73/200
  distanceThree : ∀ i j, i ≠ j → ¬ Pair.PackedEdge m i j → (¬∃ k,Pair.Shared m i j k) → product Y i j ≤ -(1/25)

theorem Faceted.extend_bounds {Y : Config} (F : Faceted Y) (ha : admissible Y) (hs : stationary Y)
    (he : energy Y≤150.881568334) (two : Valence.twoMark.Valid Valence.two)
    (cover : ∀n : V, ‖n‖=1 → ∃i,0.805<⟪n,Y i⟫)
    (H : OrientedHull F.mask Y) (near : NearBounds F.mask Y) : NonedgeBounds F.mask Y := by
  have shift {i j k} (miss : ¬ Pair.PackedEdge F.mask i j) (none : ¬∃ l,Pair.Shared F.mask i j l)
      (no3 : ¬ Pair.ThreeStep F.mask i j) (edge : Pair.PackedEdge F.mask i k) :
      k ≠ j ∧ ¬ Pair.PackedEdge F.mask k j ∧ ¬∃ l,Pair.Shared F.mask k j l := by
    refine ⟨fun e => miss (e ▸ edge),fun close => none ⟨k,edge,?_⟩,?_⟩
    · change adjacent F.mask j k=true
      rw [H.symmetric];exact close
    · rintro ⟨l,kl,jl⟩
      exact no3 ⟨k,l,edge,kl,jl⟩
  have four (i j) (ij : i≠j) (miss : ¬ Pair.PackedEdge F.mask i j)
      (none : ¬∃ k,Pair.Shared F.mask i j k) (no3 : ¬ Pair.ThreeStep F.mask i j) :
      product Y i j ≤ -(107/250) := by
    have r := farther F ha hs he two cover ij miss (T:= -0.428) (m:= -0.04) (.inl ⟨rfl,rfl⟩)
      (by norm_num; linarith only [near.distanceThree i j ij miss none])
      (fun k edge => by
        obtain ⟨kj,a,b⟩ := shift miss none no3 edge
        norm_num
        linarith only [near.distanceThree k j kj a b])
    norm_num at r
    linarith only [r]
  refine ⟨H.short_nonedge ha hs he two,near.nonopposite,near.threeCommon,near.distanceThree,four,?_⟩
  intro i j ij miss none no3 no4
  have r := farther F ha hs he two cover ij miss (T:= -0.805) (m:= -0.428) (.inr ⟨rfl,rfl⟩)
    (by norm_num; linarith only [four i j ij miss none no3])
    (fun k edge => by
      obtain ⟨kj,a,b⟩ := shift miss none no3 edge
      have no : ¬ Pair.ThreeStep F.mask k j := by
        rintro ⟨l,w,kl,lw,jw⟩
        apply no4
        refine ⟨k,w,l,edge,kl,jw,?_⟩
        change adjacent F.mask w l=true
        rw [H.symmetric];exact lw
      norm_num
      linarith only [four k j kj a b no])
  norm_num at r
  linarith only [r]
#print axioms Faceted.extend_bounds
end
end T20.CaseGeometry
