import T20.ShortArc.Contact
import T20.ShortArc.Sector
open scoped RealInnerProductSpace
namespace T20.ShortArc
open CaseGeometry CaseGeometry.ArcPath
noncomputable section

def Regime (t u v : ℝ) :=
  (0.025 ≤ t ∧ 0.425 ≤ u ∧ 0.425 ≤ v) ∨
  (-0.040 ≤ t ∧ 0.435 ≤ u ∧ 0.435 ≤ v)

variable {Y : Config} (F : Faceted Y) (ha : admissible Y) (hs : stationary Y)
    (hu : lowEnergy Y) (bound : Crossing.ExcludeMarked)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,0.805 < ⟪n,Y i⟫)
    {i j z x : Label}

theorem reverse_edge (e : Pair.PackedEdge F.mask i j) : Pair.PackedEdge F.mask j i :=
  (F.mask_sym ..).trans e

include ha hs hu bound cap in
theorem boundary_ray (iz : i≠z) (jz : j≠z) (jX : j≠x)
    (miss : ¬ Pair.PackedEdge F.mask i z) (absent : ¬ Pair.PackedEdge F.mask j x)
    (side : Pair.Shared F.mask i z x)
    (mode : Regime ⟪Y i,Y j⟫ ⟪Y i,Y z⟫ ⟪Y j,Y z⟫)
    (base : 0.4901 < ⟪Y z,Y x⟫) :
    Clear ⟪Y i,Y j⟫ ⟪Y i,Y x⟫ ⟪Y j,Y x⟫ ⟪Y i,Y z⟫ ⟪Y j,Y z⟫ ⟪Y x,Y z⟫ := by
  have sep := Separation.cap0778 ha hs hu
  have w := (sep i x ((F.edge ..).mp side.1).1).le
  have q := missing F ha hs hu bound jX absent
  have u := missing F ha hs hu bound iz miss
  have v := (sep j z jz).le
  have xr := (sep x z ((F.edge ..).mp side.2).1.symm).le
  rcases mode with ⟨ht,hi,hj⟩ | ⟨ht,hi,hj⟩
  · exact light ht w q ⟨hi,u⟩ ⟨hj,v⟩ ⟨base.le.trans_eq (real_inner_comm ..),xr⟩
  · have first := (side_of_shared F ha hs hu bound cap iz miss hi side).trans_eq (real_inner_comm ..)
    rcases le_or_gt ⟪Y j,Y z⟫ 0.445 with small|large
    · exact heavySmall ht w q ⟨hi,u⟩ ⟨hj,small⟩
        ⟨by unfold floorSide at first;linarith only [first,hi],xr⟩
    rcases le_total ⟪Y j,Y x⟫ ⟪Y i,Y z⟫ with low|high
    · exact heavyLarge ⟨hi,u⟩ ht w low ⟨hi,le_rfl⟩ ⟨hj,v⟩ ⟨first,xr⟩
    · have jze : Pair.PackedEdge F.mask j z := by
        by_contra no
        exact large.not_ge (missing F ha hs hu bound jz no)
      have shared : Pair.Shared F.mask j x z := ⟨jze,reverse_edge F side.2⟩
      have second := side_of_shared F ha hs hu bound cap jX absent (hi.trans high) shared
      exact heavyLarge ⟨hi.trans high,q⟩ ht w le_rfl ⟨hi,high⟩ ⟨hj,v⟩ ⟨second,xr⟩

#print axioms boundary_ray
end
end T20.ShortArc
