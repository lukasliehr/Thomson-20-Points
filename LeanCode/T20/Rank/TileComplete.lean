import T20.Rank.TileCover
namespace T20.Rank.Tile
open CaseGeometry FaceBinning FaceQueue Routing
noncomputable section

theorem closed {r : R} {Y : Config} (h : Hull (maskFor r) Y)
    (inside : Fits (assignment h (edges (graph r))) (entryDomain r)) (f : Fin 36) :
    ∃ i : Index, binSet r f i ∧ ∀ a,
      (qk 32 (i a).val:ℝ) ≤ prod r Y (pick r f a) ∧
      prod r Y (pick r f a) ≤ (qk 32 ((i a).val+1):ℝ) := by
  let p (a : A) := prod r Y (pick r f a)
  have hb (a : A) : 5921/20000 ≤ p a ∧ p a ≤ 389/500 :=
    edgeBand h (edges (graph r)) (pick r f a)
  let k (a : A) := assignment h (edges (graph r)) (pick r f a)
  let i (a : A) := fine (p a) (k a)
  have halve (a) : (i a).val/2=(k a).val := half .. 
  have weak (a) (hweak : (i a).val/2<16) : coord r Y f a < 0.425 := by
    rw [coord_eq]
    have u : lower 3 (k a)<sub 3 := (grids 3 (k a)).2.2.2.2.2.1.mpr ((halve a) ▸ hweak)
    exact (weak_iff (p a) (hb a).1 (hb a).2 3).mp u
  refine ⟨i,⟨?_,?_⟩,fun a => covered (p a) (hb a).1 (hb a).2⟩
  · intro a
    dsimp only
    rw [halve a]
    exact inside (pick r f a)
  · intro a b ab bad
    exact FaceGraph.one_weak (mesh_ok (graph r)) h f a b ab ⟨weak a bad.1,weak b bad.2⟩

theorem complete_cells (checks : Complete) : CheckedCells := by
  intro r Y _ _ h fit _ f
  obtain ⟨i,ok,range⟩ := closed h fit f
  obtain ⟨l,d,receipt⟩ := checks r f i ok
  have interpolation_all (a : A) :
      ∃ u ∈ Set.Icc (0:ℝ) 1, prod r Y (pick r f a)=(knotOf l i a).left+
        (((knotOf l i a).right:ℝ)-((knotOf l i a).left:ℝ))*u :=
    interpolation (range a).1 (range a).2 l
  choose u parts atCell using interpolation_all
  exact ⟨d,knotOf l i,u,assemble receipt h parts atCell⟩

theorem local_prices (checks : Complete) : LocalPrices := prices (complete_cells checks)

#print axioms closed
#print axioms local_prices
end
end T20.Rank.Tile
