import T20.Rank.SharedCell
namespace T20.Rank.Shares
open Finset CaseGeometry FaceBinning FaceQueue Tile RankAngles
noncomputable section

def smaller (S : FaceRoute.Layers) (r : R) (f : Fin 36) (i : Index) (v : Level) (L : Lines) :=
  Shares.accepted r f (knotOf v.castSucc i) (words r f (S.data v) (indices v.castSucc i) L)

def finest (D : Tables) (r : R) (f : Fin 36) (i : Index) (L : Lines) :=
  Reached (i 0) (i 1) (i 2) ∧
  (0 ≤ errors i 0 → ∀ k : K, entry r f k ≠ 0 → D.Selected i k) ∧
  Shares.accepted r f (knotOf 4 i) (fineData D r f i L) = true

def Cover (S : FaceRoute.Layers) (D : Tables) :=
  ∀ r : R, ∀ f : Fin 36, ∀ i : Index, binSet r f i →
    (∃ (v : Level) (L : Lines), Shares.smaller S r f i v L=true) ∨ ∃ L, Shares.finest D r f i L

theorem paid {r : R} {Y : Config} (hy : admissible Y) (h : Hull (maskFor r) Y)
    (fit : Fits (assignment h (edges (graph r))) (entryDomain r))
    {S : FaceRoute.Layers} {D : Tables}
    (valid : D.Valid) (angular : AngularChecks) (cover : Cover S D) (f : Fin 36) :
    (target r f:ℝ)/2^36 ≤ localPrice r Y (transfer r Y) (Tile.dihedral r Y) f := by
  obtain ⟨i,ok,range⟩ := Tile.closed h fit f
  have apply_cell (l : Scale) (d : FaceCell.Data) (align : Aligned r f d)
      (est : Estimates (knotOf l i) d) (check : Shares.accepted r f (knotOf l i) d=true) :
      (target r f:ℝ)/2^36 ≤ localPrice r Y (transfer r Y) (Tile.dihedral r Y) f := by
    have location (a : A) :
        ∃ u ∈ Set.Icc (0:ℝ) 1, Tile.prod r Y (Tile.pick r f a)=(knotOf l i a).left +
          (((knotOf l i a).right:ℝ)-((knotOf l i a).left:ℝ))*u :=
      interpolation (range a).1 (range a).2 l
    choose u parts positions using location
    exact cell_bound hy h align est parts positions check
  rcases cover r f i ok with ⟨v,L,q⟩|⟨L,hit,used,q⟩
  · exact apply_cell v.castSucc _ (matched ..) (coarse ok v _ (S.model v) L) q
  · exact apply_cell 4 _ ⟨fun _ => rfl,fun _ => rfl⟩ (top_estimates valid angular ok L hit used) q

theorem goal {S : FaceRoute.Layers} {D : Tables} (valid : D.Valid)
    (angular : AngularChecks) (cover : Cover S D) (r : R) : RecordGoal r := by
  intro Y hy hs h fit
  by_cases hu : lowEnergy Y
  · have b := Bands.all_bands (r:=r) hy hs hu ⟨h,fit⟩ Valence.twoValid (Bands.all_entries r)
    exact cost r Y hy h b (transfer r Y) (Tile.dihedral r Y)
      (dihedral_nonnegative r hy hs hu) (paid hy h fit valid angular cover)
  · unfold lowEnergy at hu
    exact (by norm_num : (150881568334 : ℝ) / 10^9 = 150.881568334).trans_lt (lt_of_not_ge hu)

/-- Finite statements on the grids and the labelled cells. The surplus
allocation is calculated from the verified integer total of each record. -/
def Numerical := AngularChecks ∧ ∃ (S : FaceRoute.Layers) (D : Tables), D.Valid ∧ Cover S D

theorem record_goals (p : Numerical) : ∀ r, RecordGoal r := by
  obtain ⟨angular,S,D,valid,cover⟩ := p
  exact goal valid angular cover

#print axioms record_goals
end
end T20.Rank.Shares
