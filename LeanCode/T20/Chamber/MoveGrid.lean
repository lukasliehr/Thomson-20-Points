import T20.Chamber.MoveCorners
namespace T20.Chamber.Move.Tile
open T20.Rank.Tile (Knot Scale subdivisions stride subindex knots knotOf knot point possible Estimates weights fine refinement interpolation half covered)
open CaseGeometry FaceBinning FaceQueue Routing
noncomputable section

abbrev Index := A → Fin 128
def binSet (r : R) (f : Fin 36) (i : Index) : Prop :=
  (∀ a, let k := 2*(pick r f a).val
        bytes (entryDomain r) k 1 ≤ (i a).val/2 ∧
          (i a).val/2 < bytes (entryDomain r) (k+1) 1) ∧
  ∀ a b, a ≠ b → ¬ ((i a).val/2<16 ∧ (i b).val/2<16)

theorem supported {r : R} {Y : Config} (h : Hull (maskFor r) Y) (f : Fin 36) :
    possible (coord r Y f) := by
  have q := FaceGraph.supported (mesh_ok (graph r)) h f
  unfold possible coord physical
  norm_num [GridSupport.support,Support8.q,CaseGeometry.supportPoly] at q ⊢
  exact q


end
end T20.Chamber.Move.Tile

namespace T20.Chamber.Move.Tile
open T20.Rank.Tile (Knot Scale subdivisions stride subindex knots knotOf knot point possible Estimates weights fine refinement interpolation half covered)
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


end
end T20.Chamber.Move.Tile

namespace T20.Chamber.Move.Tile
open T20.Rank.Tile (Knot Scale subdivisions stride subindex knots knotOf knot point possible Estimates weights fine refinement interpolation half covered)
open FaceBinning CaseGeometry
noncomputable section

def indices (l : Scale) (i : Index) := fun a => subindex l (i a)

theorem nonweak {r : R} {f : Fin 36} {i : Index} (ok : binSet r f i) (l : Scale) :
    ¬ FineCells.weak (subdivisions l) (indices l i 0) (indices l i 1) (indices l i 2) := by
  have lift (a : A) : indices l i a < subdivisions l → (i a).val/2<16 :=
    (knots l (i a)).2.2.2.2.2.2.mp
  rintro (p|p|p)
  · exact ok.2 0 1 (by decide) ⟨lift 0 p.1,lift 1 p.2⟩
  · exact ok.2 1 2 (by decide) ⟨lift 1 p.1,lift 2 p.2⟩
  · exact ok.2 2 0 (by decide) ⟨lift 2 p.1,lift 0 p.2⟩

def fieldN (l : FaceTile.Layer) (b : A → ℕ) := FaceSparse.tableN l (b 0) (b 1) (b 2)
def fieldE (l : FaceTile.Layer) (b : A → ℕ) := FaceSparse.tableE l (b 0) (b 1) (b 2)

def words (r : R) (f : Fin 36) (l : FaceTile.Layer) (b : A → ℕ) (L : A → Bool → ℤ) :
    FaceCell.Data where
  line := L
  mu a := matrixWord r (500+(tip r f a).val)
  lam k := lam r (pick r f (axis k)) (exponent k)
  supportErr := fieldE l b 0
  support i := fieldN l b i 3
  theta i a := fieldN l b i a.val
  pos a := fieldE l b (1+a.val)
  neg a := fieldE l b (4+a.val)
  cosine i k := fieldN l b i (4+k.val)
  dihed k := fieldE l b (7+k.val)

theorem matched (r f l b L) : Aligned r f (words r f l b L) := ⟨fun _ => rfl,fun _ => rfl⟩

theorem stage : ∀ j : Level, subdivisions j.castSucc=sub j := by decide +kernel

theorem point_matches (i : Index) (j : Level) (u : A → ℝ) (a : A) :
    FaceSparse.atPoint j (indices j.castSucc i a) (u a) = point (knotOf j.castSucc i) u a := by
  have hs := knots j.castSucc (i a)
  simp only [FaceSparse.atPoint,GridSupport.lerp,point,knotOf,indices,hs.2.1,hs.2.2.1,stage]
  ring

theorem coarse {r : R} {f : Fin 36} {i : Index} (ok : binSet r f i)
    (j : Level) (l : FaceTile.Layer) (valid : FaceSparse.CellEstimate l j) (L : A → Bool → ℤ) :
    Estimates (knotOf j.castSucc i) (words r f l (indices j.castSucc i) L) := by
  intro u range possible
  let b := indices j.castSucc i
  have fits (a : A) : b a < FaceSparse.size j := by
    rw [FaceSparse.size,←stage]
    exact (knots _ _).1
  let v (a : A) : Fin (FaceSparse.size j) := ⟨b a,fits a⟩
  have align (a : A) : FaceSparse.atPoint j (v a) (u a) =
      point (knotOf j.castSucc i) u a := point_matches i j u a
  have nw : ¬FineCells.weak (sub j) (v 0) (v 1) (v 2) := by
    have a := nonweak ok j.castSucc
    rw [stage] at a
    exact a
  have result := valid.bounds (v 0) (v 1) (v 2) (u 0) (u 1) (u 2)
    (range 0) (range 1) (range 2) nw (by simp only [align];exact possible)
  simp only [align] at result
  refine ⟨result.1,result.2.1,result.2.2.1,?_⟩
  intro k
  have e : 4*(axis k).val+(exponent k).val=k.val := by revert k;decide +kernel
  have last := result.2.2.2 (axis k) (exponent k)
  rw [add_assoc, e,add_assoc 7, e] at last
  exact last

#print axioms coarse
end
end T20.Chamber.Move.Tile
