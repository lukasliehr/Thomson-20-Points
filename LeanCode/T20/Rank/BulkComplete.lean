import T20.Rank.BulkTile
namespace T20.Rank.Bulk
open Finset CaseGeometry Tile FaceBinning FaceQueue RankAngles Shares
noncomputable section

def Charge (r : R) (f : Fin 36) (i : Index) : Prop :=
  ∃ (l : Scale) (d : FaceCell.Data), Aligned r f d ∧ Estimates (knotOf l i) d ∧ Good r f (knotOf l i) d

def Complete : Prop := ∀ (r : R) (f : Fin 36) (i : Index), binSet r f i → Charge r f i

theorem paid {r : R} {Y : Config} (hy : admissible Y) (h : Hull (maskFor r) Y)
    (fit : Fits (assignment h (edges (graph r))) (entryDomain r))
    (cover : Complete) (f : Fin 36) :
    (target r f:ℝ)/2^36 ≤ localPrice r Y (transfer r Y) (Tile.dihedral r Y) f := by
  obtain ⟨i,ok,range⟩ := Tile.closed h fit f
  have apply_cell (l : Scale) (d : FaceCell.Data) (align : Aligned r f d)
      (est : Estimates (knotOf l i) d) (check : Good r f (knotOf l i) d) :
      (target r f:ℝ)/2^36 ≤ localPrice r Y (transfer r Y) (Tile.dihedral r Y) f := by
    have location (a : A) :
        ∃ u ∈ Set.Icc (0:ℝ) 1, Tile.prod r Y (Tile.pick r f a)=(knotOf l i a).left +
          (((knotOf l i a).right:ℝ)-((knotOf l i a).left:ℝ))*u :=
      interpolation (range a).1 (range a).2 l
    choose u parts positions using location
    exact Bulk.cell_bound hy h align est parts positions check
  obtain ⟨l,d,align,est,b⟩ := cover r f i ok
  exact apply_cell l d align est b

theorem goal (cover : Complete) (r : R) : RecordGoal r := by
  intro Y hy hs h fit
  by_cases hu : lowEnergy Y
  · have b := Bands.all_bands (r:=r) hy hs hu ⟨h,fit⟩ Valence.twoValid (Bands.all_entries r)
    exact cost r Y hy h b (transfer r Y) (Tile.dihedral r Y)
      (dihedral_nonnegative r hy hs hu) (Bulk.paid hy h fit cover)
  · unfold lowEnergy at hu
    exact (by norm_num : (150881568334 : ℝ) / 10^9 = 150.881568334).trans_lt (lt_of_not_ge hu)

#print axioms goal
end
end T20.Rank.Bulk
