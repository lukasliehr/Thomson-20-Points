import T20.FaceRouteCell
import T20.FaceTilePhysical
namespace T20.FaceRoute
open Finset FaceGraph FaceBinning
noncomputable section
structure Aligned (c : LocalCase) (f : Facet) (v : Level) (F : FaceTile.Face) : Prop where
  bound : F.threshold=minimum c f
  mu : ∀ a,F.mu a=FaceTile.weight (rawSeed c) (500+(tip (mesh c) (oAt f a)).val)
  lam : ∀ k, let a := Fin.ofNat 3 (k.val/4)
             F.lam k=max 0 (FaceTile.weight (rawSeed c) (736+4*(eAt c f a).val+k.val%4))
  lines : ∀ a,LineControl c f a (edgeKnot v (axisBin (certified c) c.hull f v a))
      (F.line a (FaceTile.index (lane c f v) a))
private theorem averaged_axes (u : Axis → ℝ) (l : Axis → Bool → ℝ) :
    FaceCell.mean (GridSupport.weight (u 0) (u 1) (u 2))
      (fun c => l 0 (c.val.testBit 0) + l 1 (c.val.testBit 1) + l 2 (c.val.testBit 2)) =
    ∑ a, ((1-u a)*l a false + u a*l a true) := by
  simp only [FaceCell.mean,GridSupport.weight,Fin.sum_univ_succ]
  change ((1-u 0)*(1-u 1)*(1-u 2))*(l 0 false + l 1 false + l 2 false) + (((u 0)*(1-u 1)*(1-u 2))*(l 0 true + l 1 false + l 2 false) + (((1-u 0)*(u 1)*(1-u 2))*(l 0 false + l 1 true + l 2 false) + (((u 0)*(u 1)*(1-u 2))*(l 0 true + l 1 true + l 2 false) + (((1-u 0)*(1-u 1)*(u 2))*(l 0 false + l 1 false + l 2 true) + (((u 0)*(1-u 1)*(u 2))*(l 0 true + l 1 false + l 2 true) + (((1-u 0)*(u 1)*(u 2))*(l 0 false + l 1 true + l 2 true) + (((u 0)*(u 1)*(u 2))*(l 0 true + l 1 true + l 2 true) + (0)))))))) = ((1-u 0)*l 0 false+u 0*l 0 true) + (((1-u 1)*l 1 false+u 1*l 1 true) + (((1-u 2)*l 2 false+u 2*l 2 true) + (0)))
  ring
theorem lines_at (c : LocalCase) (f : Facet) (v : Level) (F : FaceTile.Face) (l : FaceTile.Layer) (h : Aligned c f v F) :
    FaceCell.mean (mass c f v) (fun i => (FaceCell.lineAt (FaceTile.asCell F l (tilePos c f v) (lane c f v)) i:ℝ))/2^36 ≤ ∑ a,radialPrice c f a := by
  let L (a : Axis) (b : Bool) : ℝ := F.line a (FaceTile.index (lane c f v) a) b
  have pw (i : FaceTile.Corner) : (FaceCell.lineAt (FaceTile.asCell F l (tilePos c f v) (lane c f v)) i:ℝ) =
        L 0 (i.val.testBit 0)+L 1 (i.val.testBit 1)+L 2 (i.val.testBit 2) := by
    rw [FaceCell.lineAt,Fin.sum_univ_three]; push_cast; rfl
  have mean := averaged_axes (frac c f v) L
  change FaceCell.mean (mass c f v) _ = _ at mean
  simp_rw [pw]
  rw [mean,sum_div]
  exact sum_le_sum fun a _ => radialLine c f a v _ (h.lines a)

private theorem angle_terms (c : LocalCase) (f : Facet) (v : Level) (F : FaceTile.Face) (align : Aligned c f v F) :
    (∑ a,(F.mu a:ℝ)*theta c f a)/2^50 =
      ∑ a,mu c (tip (mesh c) (oAt f a))*polar (mesh c) c.Y (oAt f a) := by
  rw [sum_div];apply sum_congr rfl;intro a _
  rw [align.mu,←raw_weight]; unfold theta;ring
private theorem dihedral_terms (c : LocalCase) (f : Facet) (v : Level) (F : FaceTile.Face) (align : Aligned c f v F) :
    (∑ k,(F.lam k:ℝ)*chi c f k)/2^50 =
      ∑ a,(dihedral c (eAt c f a))*chordCos (mesh c) c.Y (oAt f a) := by
  have pack (a : Axis) (r : Fin 4) :
      let k : Fin 12 := finProdFinEquiv (a,r)
      Fin.ofNat 3 (k.val/4)=a ∧ Fin.ofNat 4 (k.val%4)=r ∧ k.val%4=r.val := by revert a r;decide +kernel
  rw [← (finProdFinEquiv : Axis × Fin 4 ≃ Fin 12).sum_comp (fun k => (F.lam k:ℝ)*chi c f k),Fintype.sum_prod_type,sum_div]
  apply sum_congr rfl;intro a _
  rw [sum_div,dihedral,sum_mul];apply sum_congr rfl; intro r _
  simp only [align.lam,chi,(pack a r).1,(pack a r).2.1,(pack a r).2.2,show Fin.ofNat 4 r.val=r from Fin.ext (Nat.mod_eq_of_lt r.isLt),Z]
  ring

theorem from_local_receipt (c : LocalCase) (f : Facet) (v : Level) (l : FaceTile.Layer) (F : FaceTile.Face)
    (model : FaceSparse.CellEstimate l v) (align : Aligned c f v F)
    (u : FaceTile.Payload) (groups : List FaceTile.Group)
    (words : FaceTile.Columns u (FaceTile.original l (tilePos c f v)))
    (checked : FaceTile.run F (FaceTile.decode u FaceTile.stripes) groups=true)
    (g : FaceTile.Group) (listed : g∈groups) (hit : FaceTile.selected g.mask (lane c f v)=true) :
    (minimum c f:ℝ)/2^36 ≤ price c f := by
  have phys := from_grid c f v l model
  have zero (k) : 0≤F.lam k := by rw [align.lam];exact le_max_left .. 
  have val := FaceTile.price_of_run F l (tilePos c f v) u FaceTile.stripes groups words FaceTile.stripes_checked
    checked g listed _ hit (mass c f v) (probability c f v).1 (probability c f v).2 phys.support
      (theta c f) (chi c f) phys.lo phys.hi phys.upper zero
  have radial := lines_at c f v F l align
  have angular := angle_terms c f v F align
  have dihed := dihedral_terms c f v F align
  rw [align.bound] at val
  have accounting : price c f = (∑ a,radialPrice c f a) +
       (∑ a,mu c (tip (mesh c) (oAt f a))*polar (mesh c) c.Y (oAt f a)) -
       ∑ a, (dihedral c (eAt c f a))*chordCos (mesh c) c.Y (oAt f a) := by
    simp only [price,FaceQueue.facePrice,radialPrice,transferAt,pairAt,eAt,edgeAt,sum_add_distrib,sum_sub_distrib];ring
  rw [accounting]
  linarith only [val,radial,angular,dihed]
#print axioms from_local_receipt
end
end T20.FaceRoute
