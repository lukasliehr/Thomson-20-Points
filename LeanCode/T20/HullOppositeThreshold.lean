import T20.Five.Unique
import T20.HullDistanceExtension
import T20.HullSphereVerified
namespace T20.CaseGeometry
open ArcPath Pair.Geometry
open scoped RealInnerProductSpace
noncomputable section

def ArcPath.Hit.back {Y : Config} {F : Faceted Y} {i j : Label} (p : Hit Y F i j) :
    Hit Y F j i :=
  ⟨p.left,p.right,p.adjacent_edge,p.jk,p.jl,p.ik,p.il,p.distinct,p.b,p.a,p.c,p.d,p.k,
    p.bpos,p.apos,p.cpos,p.dpos,(add_comm ..).trans p.left_sum,p.right_sum,p.dilates,
    p.cross.trans (congrArg (p.k • ·) (add_comm ..))⟩

theorem Faceted.crossed {Y : Config} (F : Faceted Y) (ha : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    {i j : Label} (ij : i≠j) (miss : ¬Pair.PackedEdge F.mask i j)
    (h : product Y i j∈Set.Icc (0.355:ℝ) 0.445) :
    ∃ p : Hit Y F i j, triangle F.mask p.left p.right i ∧ triangle F.mask p.left p.right j := by
  have absent : adjacent F.mask i j=false := Bool.eq_false_iff.mpr miss
  have absent' : adjacent F.mask j i=false := (F.mask_sym ..).trans absent
  have cap := Faceted.cap798 ha hs hu
  have sep := Separation.cap0778 ha hs hu
  have low : 0.355≤⟪Y j,Y i⟫ := by rw [real_inner_comm (Y i) (Y j)];exact h.1
  obtain ⟨p,t⟩ := first_hit F ha (fun i j ne => (sep i j ne).le) (by norm_num : (0:ℝ)≤0.798) cap ij absent h.1
  obtain ⟨q,u⟩ := first_hit F ha (fun i j ne => (sep i j ne).le) (by norm_num : (0:ℝ)≤0.798) cap ij.symm absent' low
  have same := Five.unique_ends p q.back ha hs hu ij h
  change (q.left=p.left ∨ q.left=p.right) ∧ (q.right=p.left ∨ q.right=p.right) at same
  have a := q.distinct
  have si := u.2.2.2.2.1
  have sj := (F.mask_sym ..).trans u.2.2.2.2.2
  refine ⟨p,t,p.distinct,p.jl.symm,p.jk,p.adjacent_edge,?_,?_⟩
  · rcases same with ⟨b|b,c|c⟩ <;> grind
  · rw [F.mask_sym]
    rcases same with ⟨b|b,c|c⟩ <;> grind

theorem Faceted.nonopposite {Y : Config} (F : Faceted Y) (ha : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (H : OrientedHull F.mask Y)
    (i j : Label) (ij : i≠j) (miss : ¬Pair.PackedEdge F.mask i j) (no : ¬ Pair.Opposite F.mask i j) :
    product Y i j ≤ 71/200 := by
  by_contra! bad
  have hi := H.short_nonedge ha hs hu Valence.twoValid i j ij miss
  obtain ⟨p,t,u⟩ := F.crossed ha hs hu ij miss ⟨by linarith only [bad],by linarith only [hi]⟩
  exact no ⟨p.left,p.right,⟨t.2.2.2.2.2,u.2.2.2.2.2⟩,
    ⟨(F.mask_sym ..).trans t.2.2.2.2.1,(F.mask_sym ..).trans u.2.2.2.2.1⟩,p.adjacent_edge⟩

structure LocalDistances (m : ℕ) (Y : Config) : Prop where
  threeCommon : ∀ i j, i ≠ j → ¬ Pair.PackedEdge m i j → 3 ≤ (sharedVertices m i j).card → product Y i j ≤ 73/200
  distanceThree : ∀ i j, i ≠ j → ¬ Pair.PackedEdge m i j → (¬∃ k,Pair.Shared m i j k) → product Y i j ≤ -(1/25)

theorem Faceted.near_of_local {Y : Config} (F : Faceted Y) (ha : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (H : OrientedHull F.mask Y) (D : LocalDistances F.mask Y) : NearBounds F.mask Y :=
  ⟨F.nonopposite ha hs hu H,D.threeCommon,D.distanceThree⟩
#print axioms Faceted.nonopposite
end
end T20.CaseGeometry
