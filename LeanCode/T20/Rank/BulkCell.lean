import T20.Rank.SharedProofs
import T20.FaceSparse
namespace T20.Rank.Bulk
open Finset CaseGeometry Tile FaceBinning RankAngles Shares
noncomputable section

/-- The packed tests retain all 14 fractional bits until after averaging. -/
def Pays (z : ℤ) (d : FaceCell.Data) :=
  ∀ w : FaceCell.Corner → ℝ, (∀ j, 0 ≤ w j) → (∑ j,w j) = 1 →
    0 ≤ FaceCell.mean w (fun i => (d.support i:ℝ)) + (d.supportErr:ℝ) →
    (z:ℝ) ≤ FaceCell.mean w (fun i => (FaceCell.lineAt d i:ℝ)) +
      FaceCell.mean w (fun i => (FaceCell.numerator d i:ℝ))/16384

def Good (r : R) (f : Fin 36) (s : A → Knot) (d : FaceCell.Data) :=
  0 ≤ d.supportErr →
    (∀ a,checkLine (s a) (coefficients r f a) (d.line a)=true) ∧ Pays (target r f) d

private theorem averaged_axes (u : A → ℝ) (l : A → Bool → ℝ) :
    FaceCell.mean (GridSupport.weight (u 0) (u 1) (u 2))
      (fun c => l 0 (c.val.testBit 0) + l 1 (c.val.testBit 1) + l 2 (c.val.testBit 2)) =
    ∑ a, ((1-u a)*l a false + u a*l a true) := by
  simp only [FaceCell.mean,GridSupport.weight,Fin.sum_univ_succ]
  change ((1-u 0)*(1-u 1)*(1-u 2))*(l 0 false + l 1 false + l 2 false) + (((u 0)*(1-u 1)*(1-u 2))*(l 0 true + l 1 false + l 2 false) + (((1-u 0)*(u 1)*(1-u 2))*(l 0 false + l 1 true + l 2 false) + (((u 0)*(u 1)*(1-u 2))*(l 0 true + l 1 true + l 2 false) + (((1-u 0)*(1-u 1)*(u 2))*(l 0 false + l 1 false + l 2 true) + (((u 0)*(1-u 1)*(u 2))*(l 0 true + l 1 false + l 2 true) + (((1-u 0)*(u 1)*(u 2))*(l 0 false + l 1 true + l 2 true) + (((u 0)*(u 1)*(u 2))*(l 0 true + l 1 true + l 2 true) + (0)))))))) = ((1-u 0)*l 0 false+u 0*l 0 true) + (((1-u 1)*l 1 false+u 1*l 1 true) + (((1-u 2)*l 2 false+u 2*l 2 true) + (0)))
  ring


theorem cell_bound {r : R} {Y : Config} {f : Fin 36} {s : A → Knot} {d : FaceCell.Data}
    (hy : admissible Y) (h : Hull (maskFor r) Y) (link : Aligned r f d) (model : Estimates s d)
    {u : A → ℝ} (parts : ∀ a, u a ∈ Set.Icc (0:ℝ) 1)
    (loc : ∀ a, Tile.prod r Y (Tile.pick r f a) = point s u a) (paid : Good r f s d) :
    (target r f:ℝ)/2^36 ≤ localPrice r Y (transfer r Y) (dihedral r Y) f := by
  have eq : point s u = coord r Y f := funext fun a => ((coord_eq r Y f a).trans (loc a)).symm
  have ok := model u parts (eq.symm ▸ supported h f)
  dsimp only at ok
  rw [eq] at ok
  obtain ⟨active,supp,both,cos⟩ := ok
  have facts := paid active
  have nonnegative (k) : 0 ≤ d.lam k := by rw [link.lam];exact le_max_left ..
  have core := facts.2 (weights u)
    (GridSupport.weight_nonneg (parts 0) (parts 1) (parts 2)) (GridSupport.weight_sum ..) supp
  have costs := FaceCell.numerator_mean d (weights u) (GridSupport.weight_sum ..) (theta r Y f) (chi r Y f)
    (fun a => (angle_eq r Y f a) ▸ (both a).1)
    (fun a => (angle_eq r Y f a) ▸ (both a).2)
    (fun k => (rotated r Y f k) ▸ cos k) nonnegative
  let L (a : A) (b : Bool) : ℝ := d.line a b
  have jump (i : FaceCell.Corner) : (FaceCell.lineAt d i:ℝ) =
      L 0 (i.val.testBit 0)+L 1 (i.val.testBit 1)+L 2 (i.val.testBit 2) := by
    rw [FaceCell.lineAt,Fin.sum_univ_three];push_cast;rfl
  have wb : FaceCell.mean (weights u) (fun i => (FaceCell.lineAt d i:ℝ)) ≤
      2^36 * ∑ a, radial r Y f a := by
    simp_rw [jump]
    rw [weights,averaged_axes u L,mul_sum]
    refine sum_le_sum fun a _ => radial_bound r hy f a ?_ (parts a) (loc a)
    unfold Controls
    exact of_decide_eq_true (facts.1 a)
  rw [account link]
  linarith only [core,wb,costs]

#print axioms cell_bound
end
end T20.Rank.Bulk
