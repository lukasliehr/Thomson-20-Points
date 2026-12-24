import T20.Rank.TileComplete
import T20.FaceRouteNumerical
namespace T20.Rank.Tile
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
end T20.Rank.Tile
