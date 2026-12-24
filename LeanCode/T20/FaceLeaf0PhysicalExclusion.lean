import T20.FaceLeaf0Enclosure
namespace T20.FaceLeaf0
open Finset CaseGeometry
noncomputable section

private theorem sumOfNat (n : Nat) [NeZero n] (F : Fin n → ℝ) :
    ∑ i ∈ range n,F (Fin.ofNat n i) = ∑ i,F i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => congrArg F (Fin.ext (Nat.mod_eq_of_lt i.isLt))

private theorem sum_radial (Y : Config) : (∑ f,∑ a, radiusTerm Y f a) = ∑ f,∑ a,edgeCharge Y f a := by
  have one (f : Facet) (a : Axis) : radiusTerm Y f a = edgeCharge Y f a+transfer f a (productAt Y f a) := by
    simp only [radiusTerm,edgeCharge,pairCharge,(edge_actual f a).1,(edge_actual f a).2]
    ring
  simp_rw [one,sum_add_distrib,transfers_sum,add_zero]

/-- Physical exclusion on census row zero assuming the remaining certified bounds on
support, angles and weighted dihedrals for its selected interpolation cells. -/
theorem exclude_of_enclosed (Y : Config) (hy : admissible Y) (h : Hull mask Y)
    (hs : ∀ f, Enclosed Y h f) : (150881568334:ℝ)/10^9 < energy Y := by
  have dom : Pair.Accounting.InMaskDomains mask Y := by
    intro i j hij
    simpa only [Harmonic.dot3_inner,product] using h.pairs i j hij
  obtain ⟨w,budget⟩ := physical_budget Y hy dom
  let u : LeafPoint := ⟨addressAt h,fun f => distribution (hs f),w⟩
  have numeric := table_exclusion u
  have ranges : (∑ i ∈ range 20,(X (500+i):ℝ)*Real.pi*2048) = ∑ i : Labels,(X (500+i.val):ℝ)*Real.pi*2048 :=
    (Fin.sum_univ_eq_sum_range _ 20).symm
  unfold tableValue at numeric
  change _ < (_ - (∑ i ∈ range 20,(X (500+i):ℝ)*Real.pi*2048) +
    (∑ i ∈ range 190,nonedgeValue (Fin.ofNat 190 i) (w (Fin.ofNat 190 i))) +
    ∑ i ∈ range 36,faceValue u (Fin.ofNat 36 i))/2^36 at numeric
  rw [ranges,sumOfNat 190 (fun i => nonedgeValue i (w i)),sumOfNat 36 (faceValue u)] at numeric
  have faceBound (f : Facet) : faceValue u f /2^36 ≤ (∑ a,radiusTerm Y f a) + Aterm Y f /2^50 :=
    face_at_hull Y hy h f (hs f)
  have faces := sum_le_sum (s := (univ : Finset Facet)) fun f _ => faceBound f
  rw [sum_add_distrib,sum_radial,← sum_div,← sum_div] at faces
  linarith only [budget,angular_budget Y h,faces,numeric]
#print axioms exclude_of_enclosed
end
end T20.FaceLeaf0
