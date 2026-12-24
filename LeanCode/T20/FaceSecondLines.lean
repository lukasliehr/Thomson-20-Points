import T20.FaceSecondCase
namespace T20.FaceSecond
open Finset FaceGraph FaceBinning FaceRoute
noncomputable section
private abbrev S := FaceTile.Leaf00001.seed
private theorem integer_total (F : Nat → ℤ) (n : Nat) : FacePilot.total F n=∑ i : Fin n,F i.val := by
  exact_mod_cast FaceLeaf0.total_real F n
private theorem size_bound : ∀ v : Level,v.val<2 → ∀ q : Fin (4*sub v),(4*sub v-8)+q.val<24 := by decide +kernel

theorem reconcile {c : LocalCase} (f : Facet) (v : Level) (a : Axis) :
    8*FacePlan.origin (tilePos c f v) a+(FaceTile.index (lane c f v) a).val=axisBin (certified c) c.hull f v a := by
  let r := FacePlan.physicalRay (certified c) c.hull f
  have located := FacePlan.coordinate_on (certified c) c.hull f v a
  dsimp only at located
  rw [(pos_real c f v).1,(pos_real c f v).2] at located
  simpa only [FaceTile.cubeIndex,FacePlan.origin,Nat.mul_comm _ 8] using located

theorem aligned (Y : Config) (hy : admissible Y) (hull : CaseGeometry.Hull mask Y)
    (f : Facet) (v : Level) (lo : v.val<2) :
    let c := item Y hy hull
    Aligned c f v (FaceTile.Leaf00001.face f (4*sub v) (tilePos c f v)) := by
  let c := item Y hy hull
  let n := 4*sub v
  let F := FaceTile.Leaf00001.face f n (tilePos c f v)
  have wt (k : Nat) : FaceTile.weight S k=FaceTile.weight (rawSeed c) k := weight_equal (root_eq ..) k
  have vert (a : Axis) : FaceTile.third S f a=(tip (mesh c) (oAt f a)).val := by
    rw [FaceTile.third,mesh_eq Y hy hull];exact face_vertices c f a
  have eid (a : Axis) : FaceTile.edgeId S f a=(eAt c f a).val := by
    rw [FaceTile.edgeId,mesh_eq Y hy hull];exact face_edge c f a
  change Aligned c f v F
  constructor
  · change FaceQueue.signed64 (Routing.bytes FaceTile.Leaf00001.book (8*(192+f.val)) 8)=_
    rw [book_eq Y hy hull];rfl
  · intro a
    have val := ((FaceTile.Leaf00001.actual_factors f).1 a).1
    change F.mu a = FaceTile.weight S (500+FaceTile.third S f a) at val
    rw [val,vert,wt]
  · intro k;dsimp only
    have val := (FaceTile.Leaf00001.actual_factors f).2 k
    change 0≤F.lam k ∧ F.lam k≤2^26 ∧ F.lam k=FaceTile.weight S (736+4*FaceTile.edgeId S f (k.val/4)+k.val%4) at val
    have q := val.2.2
    have e : FaceTile.edgeId S f (k.val/4)=(eAt c f (Fin.ofNat 3 (k.val/4))).val := by simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt (show k.val/4<3 by omega)] using eid (Fin.ofNat 3 (k.val/4))
    rw [e,wt] at q;rw [←q,max_eq_right val.1]
  · intro a j
    let q := axisBin (certified c) c.hull f v a
    let b := (4*sub v-8)+q
    have b24 := size_bound v lo ⟨q,(grids v _).1⟩
    let x : Fin (FaceTile.allKnots S) := ⟨b,b24⟩
    have atLine (val : Bool) : F.line a (FaceTile.index (lane c f v) a) val=FaceTile.stored S f a x val := by
      let idx := (FaceTile.index (lane c f v) a).val
      change FaceTile.unsignedLine (FaceTile.Leaf00001.lines f)
        (2*(a.val*24+(n-8)+8*FacePlan.origin (tilePos c f v) a+idx)+val.toNat) =
        FaceTile.unsignedLine (FaceTile.Leaf00001.lines f) (2*(a.val*24+b)+val.toNat)
      have e : 8*FacePlan.origin (tilePos c f v) a+idx=q := reconcile f v a
      congr 1; dsimp [b,n];omega
    have check := FaceTile.Leaf00001.certified_lines f a x j
    unfold FaceTile.adjusted at check
    dsimp only at check
    rw [integer_total,integer_total] at check
    rw [atLine,atLine]
    have vals (l : Fin 11) := z_eq Y hy hull f a l
    simpa only [vals,S,c,x,b,q,n,edgeKnot,FaceControl.loss,FaceEdge.stored,FaceTile.unsignedLine,mul_comm (FacePilot.signed _ _ _),sub_sub_eq_add_sub] using check
#print axioms aligned
end
end T20.FaceSecond
