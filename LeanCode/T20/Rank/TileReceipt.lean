import T20.Rank.TileRadial
import T20.Rank.TileBounds
import T20.FaceRouteCell
namespace T20.Rank.Tile
open Finset CaseGeometry Faces FaceBinning FaceQueue
noncomputable section

def weights (u : A → ℝ) := GridSupport.weight (u 0) (u 1) (u 2)

private theorem averaged_axes (u : A → ℝ) (l : A → Bool → ℝ) :
    FaceCell.mean (GridSupport.weight (u 0) (u 1) (u 2))
      (fun c => l 0 (c.val.testBit 0) + l 1 (c.val.testBit 1) + l 2 (c.val.testBit 2)) =
    ∑ a, ((1-u a)*l a false + u a*l a true) := by
  simp only [FaceCell.mean,GridSupport.weight,Fin.sum_univ_succ]
  change ((1-u 0)*(1-u 1)*(1-u 2))*(l 0 false + l 1 false + l 2 false) + (((u 0)*(1-u 1)*(1-u 2))*(l 0 true + l 1 false + l 2 false) + (((1-u 0)*(u 1)*(1-u 2))*(l 0 false + l 1 true + l 2 false) + (((u 0)*(u 1)*(1-u 2))*(l 0 true + l 1 true + l 2 false) + (((1-u 0)*(1-u 1)*(u 2))*(l 0 false + l 1 false + l 2 true) + (((u 0)*(1-u 1)*(u 2))*(l 0 true + l 1 false + l 2 true) + (((1-u 0)*(u 1)*(u 2))*(l 0 false + l 1 true + l 2 true) + (((u 0)*(u 1)*(u 2))*(l 0 true + l 1 true + l 2 true) + (0)))))))) = ((1-u 0)*l 0 false+u 0*l 0 true) + (((1-u 1)*l 1 false+u 1*l 1 true) + (((1-u 2)*l 2 false+u 2*l 2 true) + (0)))
  ring


/-- One accepted physical cell. Every control is tied to the same record,
edge, orientation and knot as the price on the left hand side. -/
structure Cell (r : R) (Y : Config) (f : Fin 36) (d : FaceCell.Data)
    (s : A → Knot) (u : A → ℝ) : Prop where
  linked : Aligned r f d
  part : ∀ a, u a ∈ Set.Icc (0:ℝ) 1
  knot : ∀ a, prod r Y (pick r f a) = ((s a).left:ℝ) +
    (((s a).right:ℝ)-((s a).left:ℝ))*u a
  controls : ∀ a, Controls (s a) (coefficients r f a) (d.line a false) (d.line a true)
  support : 0 ≤ FaceCell.mean (weights u) (fun i => (d.support i:ℝ)) + (d.supportErr:ℝ)
  lower : ∀ a, FaceCell.mean (weights u) (fun i => (d.theta i a:ℝ))-(d.pos a:ℝ) ≤ theta r Y f a
  upper : ∀ a, theta r Y f a ≤ FaceCell.mean (weights u) (fun i => (d.theta i a:ℝ))+(d.neg a:ℝ)
  cosine : ∀ k, chi r Y f k ≤ FaceCell.mean (weights u) (fun i => (d.cosine i k:ℝ))+(d.dihed k:ℝ)
  corners : FaceCell.check d (marginWord r f) = true

theorem Cell.price {r : R} {Y : Config} {f : Fin 36} {d : FaceCell.Data}
    {s : A → Knot} {u : A → ℝ} (hy : admissible Y) (h : Cell r Y f d s u) :
    (marginWord r f:ℝ)/2^36 ≤ localPrice r Y (transfer r Y) (dihedral r Y) f := by
  apply from_cell _ h.corners (w:=weights u)
  refine ⟨h.linked,GridSupport.weight_nonneg (h.part 0) (h.part 1) (h.part 2),
    GridSupport.weight_sum ..,h.support,h.lower,h.upper,h.cosine,?_⟩
  let L (a : A) (b : Bool) : ℝ := d.line a b
  have eq (i : FaceCell.Corner) : (FaceCell.lineAt d i:ℝ) =
      L 0 (i.val.testBit 0)+L 1 (i.val.testBit 1)+L 2 (i.val.testBit 2) := by
    rw [FaceCell.lineAt,Fin.sum_univ_three];push_cast;rfl
  simp_rw [eq]
  rw [weights,averaged_axes u L,mul_sum]
  exact sum_le_sum fun a _ => radial_bound r hy f a (h.controls a) (h.part a) (h.knot a)

def CheckedCells : Prop :=
  ∀ r : R, ∀ Y : Config, admissible Y → stationary Y → ∀ h : Hull (maskFor r) Y,
    Fits (assignment h (edges (graphId (fileFor r)))) (entryDomain r) →
    lowEnergy Y → ∀ f : Fin 36, ∃ d s u, Cell r Y f d s u

theorem prices (h : CheckedCells) : LocalPrices := by
  intro r Y ha hs hull fit hu
  refine ⟨transfer r Y,dihedral r Y,dihedral_nonnegative r ha hs hu,?_⟩
  intro f
  obtain ⟨_,_,_,cell⟩ := h r Y ha hs hull fit hu f
  exact cell.price ha

#print axioms prices
end
end T20.Rank.Tile
