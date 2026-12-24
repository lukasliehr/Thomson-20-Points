import T20.V16.Tile
namespace T20.V16
open T20.Inner Finset CaseGeometry GeometryC12Weights
open scoped Classical
noncomputable section
variable {Y : Config} (F : Faceted Y)

theorem hands (i j : I) :
    hand Y F i j + hand Y F j i =
      piece (product Y i j) (product Y i (F.nextLabel i j)) (product Y j (F.nextLabel i j))+
      piece (product Y i j) (product Y i (F.nextLabel j i)) (product Y j (F.nextLabel j i)) := by
  simp only [hand,piece,show product Y j i=product Y i j from real_inner_comm ..]
  rw [face_flip _ (product Y j _) _,tilt_flip _ (product Y j (F.nextLabel j i)) _,
      tilt_flip _ (product Y j (F.nextLabel i j)) _]
  ring

theorem price_pair (hy : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (i j : I) : shareSum (sidePrice Y F) i j=directed Y F i j+directed Y F j i := by
  rw [directed,directed,F.mask_sym j i]
  by_cases edge : adjacent F.mask i j=true
  · rw [if_pos edge,if_pos edge,hands]
    obtain ⟨eq,ne⟩ := sides Y F hy hs hu i j edge
    have e : shareSum (sidePrice Y F) i j =
        ∑ k ∈ univ.filter (triangle F.mask i j), piece (product Y i j) (product Y i k) (product Y j k) := by
      rw [sum_filter,shareSum]
      apply sum_congr rfl
      intro k _
      by_cases t : triangle F.mask i j k
      · simp [sidePrice,t,t.2.2.1.symm,t.2.1]
      · simp [sidePrice,t]
    rw [e,eq,sum_pair ne]
  · rw [if_neg edge,if_neg edge,zero_add]
    apply sum_eq_zero
    intro k _
    have no : ¬triangle F.mask i j k := fun h => edge h.2.2.2.1
    simp [sidePrice,no]

def actualCost := shares (sidePrice Y F)
theorem cost_exact (hy : admissible Y) (hs : stationary Y) (hu : lowEnergy Y) :
    retainedSlack F=triples (actualCost F) := by
  rw [retained_sum,actualCost,←share_identity]
  have split := T20.Inner.split_pair (directed Y F)
  have e (i j : I) : (if i≠j then directed Y F i j else 0)=directed Y F i j := by
    by_cases h : i=j
    · subst j
      simp [directed,F.mask_loop]
    · simp [h]
  simp only [e] at split
  rw [split]
  exact congrArg pairs (funext fun i=>funext fun j=>(price_pair F hy hs hu i j).symm)

theorem degree_of_local (ha : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (upper : ∀ i,(F.atlas.nbr i).card≤7) (h : OrientedHull F.mask Y) (near : NonedgeBounds F.mask Y)
    (localBounds : Data.LocalBounds dataH Y F (actualCost F)) : DegreeComparison F :=
  comparison ha hs hu upper h near localBounds (cost_exact F ha hs hu).le

#print axioms degree_of_local
end
end T20.V16
