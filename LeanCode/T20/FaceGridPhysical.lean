import T20.FacePlanRay
import T20.FaceLeaf0FineLayout
import T20.FaceSparsePlane
import T20.FinePhysicalCells
import T20.DihedralGrid
namespace T20.FaceSparse
open FaceTile FacePlan FaceBinning CaseGeometry
noncomputable section
def fromPlanes (n : Nat) (nodes : Fin (n+1) → Nat) [NeZero n] (errors : Fin n → Nat) : Layer :=
  ⟨n,fun i => nodes (Fin.ofNat (n+1) i),fun i => errors (Fin.ofNat n i)⟩
def tableN (l : Layer) (x y z : Nat) (c : Corner) (w : Nat) := readN l (position x y z) (number x y z) c w
def tableE (l : Layer) (x y z w : Nat) := readE l (position x y z) (number x y z) w
private theorem bv {n} (i : Fin n) (b : Bool) : (Dihedral.bumpNode i b).val=i.val+b.toNat := by cases b <;> rfl

theorem decodeNode {n : Nat} [NeZero n] (N : Fin (n+1) → Nat) (E : Fin n → Nat)
    (x y z : Fin n) (c : Corner) (w : Nat) :
    tableN (fromPlanes n N E) x y z c w = Support8.readI32 (N (Dihedral.bumpNode x (c.val.testBit 0)))
      ((((Dihedral.bumpNode y (c.val.testBit 1)).val*(n+1)+(Dihedral.bumpNode z (c.val.testBit 2)).val)*16)+w) := by
  have xn := atTile x.val y.val z.val
  have size : x.val+(c.val.testBit 0).toNat<n+1 := by cases h : c.val.testBit 0 <;> simp <;> omega
  have b : Fin.ofNat (n+1) (x.val+(c.val.testBit 0).toNat)=Dihedral.bumpNode x (c.val.testBit 0) :=
    Fin.ext ((Nat.mod_eq_of_lt size).trans (bv ..).symm)
  simp only [tableN,readN,nodeIndex,xn.1,xn.2.1,xn.2.2,fromPlanes,show (0:Axis).val=0 from rfl,show (1:Axis).val=1 from rfl,show (2:Axis).val=2 from rfl,b,bv,FaceLeaf0.signed32]
theorem decodeErr {n : Nat} [NeZero n] (N : Fin (n+1) → Nat) (E : Fin n → Nat)
    (x y z : Fin n) (w : Nat) :
    tableE (fromPlanes n N E) x y z w = Support8.readI32 (E x) ((y.val*n+z.val)*19+w) := by
  have xy := atTile x.val y.val z.val
  simp only [tableE,readE,xy.1,xy.2.1,xy.2.2,fromPlanes,show Fin.ofNat n x.val=x from Fin.ext (Nat.mod_eq_of_lt x.isLt),FaceLeaf0.signed32]

def size (v : Level) := 4*sub v
def atPoint (v : Level) (k : Nat) (u : ℝ) := GridSupport.lerp u (qk (sub v) k) (qk (sub v) (k+1))

structure CellEstimate (l : Layer) (v : Level) : Prop where
  bounds (x y z : Fin (size v)) (s t d : ℝ) (hs : s∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1)
    (hd : d∈Set.Icc 0 1) (nw : ¬FineCells.weak (sub v) x.val y.val z.val)
    (feasible : 0 ≤ GridSupport.support (Support8.q:ℝ) (atPoint v x s) (atPoint v y t) (atPoint v z d)) :
    0 ≤ tableE l x y z 0 ∧
    0 ≤ FaceCell.mean (GridSupport.weight s t d) (fun i => (tableN l x y z i 3:ℝ)) + (tableE l x y z 0:ℝ) ∧
    (∀ a : Axis, let M := FaceCell.mean (GridSupport.weight s t d) (fun i => (tableN l x y z i a.val:ℝ))
                 let θ := AngleCells.thetaAt (atPoint v x s) (atPoint v y t) (atPoint v z d) a
                 M-(tableE l x y z (1+a.val):ℝ) ≤ 2^24*θ ∧ 2^24*θ ≤ M+(tableE l x y z (4+a.val):ℝ)) ∧
    ∀ (a : Axis) (e : Fin 4), 2^24*Dihedral.rotatedVal a (2*e.val+1) (atPoint v x s) (atPoint v y t) (atPoint v z d) ≤
      FaceCell.mean (GridSupport.weight s t d) (fun i => (tableN l x y z i (4+4*a.val+e.val):ℝ)) + (tableE l x y z (7+4*a.val+e.val):ℝ)

theorem weakDomain {m : FaceGraph.Mesh} (ok : FaceGraph.check m=true) {Y : Label → V} (h : Hull m.mask Y)
    (f : Fin 36) (v : Level) : ¬FineCells.weak (sub v)
      (FaceGraph.axisBin ok h f v 0) (FaceGraph.axisBin ok h f v 1) (FaceGraph.axisBin ok h f v 2) := by
  rintro (p|p|p)
  · exact FaceGraph.weak_bins ok h f v 0 1 (by decide) p
  · exact FaceGraph.weak_bins ok h f v 1 2 (by decide) p
  · exact FaceGraph.weak_bins ok h f v 2 0 (by decide) p
theorem actualPoint {m : FaceGraph.Mesh} (ok : FaceGraph.check m=true) {Y : Label → V} (h : Hull m.mask Y)
    (f : Fin 36) (v : Level) (a : Axis) :
    atPoint v (FaceGraph.axisBin ok h f v a) (FaceGraph.localFrac ok h f v a)=FaceGraph.productAt m Y f a := by
  unfold atPoint; rw [grid_real,grid_real]; exact (FaceGraph.inside ok h f v a).2

theorem feasible {m : FaceGraph.Mesh} (ok : FaceGraph.check m=true) {Y : Label → V} (h : Hull m.mask Y)
    (f : Fin 36) (v : Level) : 0≤ GridSupport.support (Support8.q:ℝ) (atPoint v (FaceGraph.axisBin ok h f v 0) (FaceGraph.localFrac ok h f v 0))
      (atPoint v (FaceGraph.axisBin ok h f v 1) (FaceGraph.localFrac ok h f v 1)) (atPoint v (FaceGraph.axisBin ok h f v 2) (FaceGraph.localFrac ok h f v 2)) := by
  simp only [actualPoint]
  have q := FaceGraph.supported ok h f
  norm_num [GridSupport.support,Support8.q,CaseGeometry.supportPoly] at q ⊢;exact q
#print axioms feasible
end
end T20.FaceSparse
