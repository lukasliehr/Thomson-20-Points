import T20.FaceLeaf0Transfer
import T20.FaceLeaf0PhysicalEdge
namespace T20.FaceLeaf0
open Finset FaceBinning CaseGeometry
noncomputable section
def abc {Y : Labels → V} (h : Hull mask Y) (f : Facet) (a : Axis) :=
  let b := located h f
  fraction (levelOf b) (coordinate b a) (productAt Y f a)
def massAt {Y : Labels → V} (h : Hull mask Y) (f : Facet) := GridSupport.weight (abc h f 0) (abc h f 1) (abc h f 2)
theorem massAt_nonneg {Y : Labels → V} (h : Hull mask Y) (f : Facet) : ∀ i, 0 ≤ massAt h f i :=
  GridSupport.weight_nonneg (located_lerp h f 0).1 (located_lerp h f 1).1 (located_lerp h f 2).1
theorem massAt_total {Y : Labels → V} (h : Hull mask Y) (f : Facet) : ∑ i,massAt h f i = 1 :=
  GridSupport.weight_sum _ _ _

private theorem coord_lt (b : Cube) (a : Axis) : coordinate b a < n b.fine := by
  simp only [coordinate]; split <;> first | exact b.x.isLt | split <;> first | exact b.y.isLt | exact b.z.isLt
def axisKnot (b : Cube) (a : Axis) : Knot :=
  ⟨(if b.fine then 8 else 0)+coordinate b a, by have := coord_lt b a; cases hh : b.fine <;> simp [hh,n] at * <;> omega⟩
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem gridEq (b : Cube) (a : Axis) :
    FaceEdge.left (edgeBin (axisKnot b a)) = qk (sub (levelOf b)) (coordinate b a) ∧
    FaceEdge.right (edgeBin (axisKnot b a)) = qk (sub (levelOf b)) (coordinate b a+1) := by
  have q : ∀ fine : Bool, ∀ i : Fin (n fine), let ix := Fin.ofNat 24 ((if fine then 8 else 0)+i.val)
    FaceEdge.left (edgeBin ix) = qk (sub (if fine then 1 else 0)) i.val ∧
    FaceEdge.right (edgeBin ix) = qk (sub (if fine then 1 else 0)) (i.val+1) := by decide +kernel
  have z := q b.fine ⟨_,coord_lt b a⟩
  have eq : Fin.ofNat 24 ((if b.fine then 8 else 0)+coordinate b a) = axisKnot b a := Fin.ext (Nat.mod_eq_of_lt (axisKnot b a).isLt)
  simpa only [eq,levelOf] using z

private theorem pairs_match : ∀ f a, firstV (edgePair f a) = first (edgeOf f a) ∧ secondV (edgePair f a) = lastV (edgeOf f a) := by decide +kernel
def radiusTerm (Y : Labels → V) (f : Facet) (a : Axis) : ℝ :=
  let e := edgeOf f a
  ‖Y (first e) - Y (lastV e)‖⁻¹/2 - Harmonic.bandKernel Y Pair.Accounting.rowRank faceFactor (first e) (lastV e) +
    transfer f a (productAt Y f a)
theorem line_at_point (Y : Config) (hy : admissible Y) (h : Hull mask Y) (f : Facet) (a : Axis) :
    let x := axisKnot (located h f) a
    ((1-abc h f a)*(line f a x false:ℝ) + abc h f a*(line f a x true:ℝ))/2^36 ≤ radiusTerm Y f a := by
  let b := located h f
  let k := coordinate b a
  let x := axisKnot b a
  have m := located_lerp h f a
  have loc : productAt Y f a = (FaceEdge.left (edgeBin x):ℝ) + ((FaceEdge.right (edgeBin x):ℝ)-(FaceEdge.left (edgeBin x):ℝ))*abc h f a := by
    rw [(gridEq b a).1,(gridEq b a).2,grid_real,grid_real]
    have m2 := m.2
    change GridSupport.lerp (abc h f a) (GridAngle.knot (sub (levelOf b)) k) (GridAngle.knot (sub (levelOf b)) (k+1)) = productAt Y f a at m2
    rw [← m2]; unfold GridSupport.lerp; ring
  have pay := edge_physical Y hy f a x (abc h f a) m.1.1 m.1.2
  simp only [(pairs_match f a).1,(pairs_match f a).2,Harmonic.dot3_inner] at pay
  exact pay loc
private theorem averaged_axes (u : Axis → ℝ) (l : Axis → Bool → ℝ) :
    FaceCell.mean (GridSupport.weight (u 0) (u 1) (u 2))
      (fun c => l 0 (c.val.testBit 0) + l 1 (c.val.testBit 1) + l 2 (c.val.testBit 2)) =
    ∑ a, ((1-u a)*l a false + u a*l a true) := by
  simp only [FaceCell.mean,GridSupport.weight,Fin.sum_univ_succ]
  change ((1-u 0)*(1-u 1)*(1-u 2))*(l 0 false + l 1 false + l 2 false) + (((u 0)*(1-u 1)*(1-u 2))*(l 0 true + l 1 false + l 2 false) + (((1-u 0)*(u 1)*(1-u 2))*(l 0 false + l 1 true + l 2 false) + (((u 0)*(u 1)*(1-u 2))*(l 0 true + l 1 true + l 2 false) + (((1-u 0)*(1-u 1)*(u 2))*(l 0 false + l 1 false + l 2 true) + (((u 0)*(1-u 1)*(u 2))*(l 0 true + l 1 false + l 2 true) + (((1-u 0)*(u 1)*(u 2))*(l 0 false + l 1 true + l 2 true) + (((u 0)*(u 1)*(u 2))*(l 0 true + l 1 true + l 2 true) + (0)))))))) = ((1-u 0)*l 0 false+u 0*l 0 true) + (((1-u 1)*l 1 false+u 1*l 1 true) + (((1-u 2)*l 2 false+u 2*l 2 true) + (0)))
  ring
private theorem point_line (f : Facet) (b : Cube) (i : Corner) :
    localLine f b i = line f 0 (axisKnot b 0) (i.val.testBit 0) + line f 1 (axisKnot b 1) (i.val.testBit 1) +
      line f 2 (axisKnot b 2) (i.val.testBit 2) := by
  simp [localLine,line,axisKnot,coordinate,Nat.add_assoc]

theorem line_mean (Y : Config) (hy : admissible Y) (h : Hull mask Y) (f : Facet) :
    FaceCell.mean (massAt h f) (fun i => (localLine f (located h f) i:ℝ)) / 2^36 ≤ ∑ a, radiusTerm Y f a := by
  let L (a : Axis) (v : Bool) : ℝ := line f a (axisKnot (located h f) a) v
  have e : FaceCell.mean (massAt h f) (fun i => (localLine f (located h f) i:ℝ)) =
      ∑ a, ((1-abc h f a)*L a false + abc h f a*L a true) := by
    simpa only [massAt,point_line,Int.cast_add,L] using averaged_axes (abc h f) L
  rw [e,sum_div]
  exact sum_le_sum fun a _ => line_at_point Y hy h f a
#print axioms line_mean
end
end T20.FaceLeaf0
