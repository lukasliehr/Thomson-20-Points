import T20.FaceRouteControls
import T20.FacePlanLiveCells
namespace T20.FaceRoute
open Finset FaceGraph FaceBinning FacePlan
noncomputable section
structure Layers where
  data : Level → FaceTile.Layer
  model : ∀ v,FaceSparse.CellEstimate (data v) v
/-- The physical layer is the only real-valued input. Each receipt below uses the
source columns, signed factors, integer endpoint comparisons and dual group masks. -/
structure LocalPacket (c : LocalCase) (f : Facet) (geometry : Layers) where
  original : FaceSparse.Page
  source : original.plan.source=c.page.original
  graph : original.graph=c.graph
  pass : FacePlan.pass original.graph original.plan c.i f=true
  lambda : nonnegative (rawSeed c)=true
  live : ∀ v : Level, v.val≤FacePlan.depthFor (Routing.bytes original.plan.source.address (126*c.i.val+16) 1) → FacePlan.liveTest (geometry.data v) v.val (tilePos c f v)=true
  lines : ∀ v : Level, v.val≤FacePlan.depthFor (Routing.bytes original.plan.source.address (126*c.i.val+16) 1) → lineCheck (rawSeed c) (FaceSparse.leafLines original c.i) f v=true
  tile : (v : Level) → FaceTile.Payload
  columns : ∀ v : Level, v.val≤FacePlan.depthFor (Routing.bytes original.plan.source.address (126*c.i.val+16) 1) → FaceTile.Columns (tile v) (FaceTile.original (geometry.data v) (tilePos c f v))
  numerical : ∀ v : Level, v.val≤FacePlan.depthFor (Routing.bytes original.plan.source.address (126*c.i.val+16) 1) → let d := v.val
    FaceSparse.oneTile (FaceSparse.seed original c.i) (FaceSparse.leafLines original c.i) (FaceSparse.fee original c.i f) f d
       (FacePlan.faceRecord original.plan c.i f) (FacePlan.directory original.plan c.i f) (tilePos c f v) (tile v) = true

theorem fieldPage (p : FaceQueue.Page) (i : Nat) (f : Fin 36) :
    FaceQueue.bookFace (FaceQueue.recordBook p i) f = FaceQueue.signed64 (Routing.bytes p.book (1824*i+8*(192+f.val)) 8) := by
  unfold FaceQueue.bookFace FaceQueue.recordBook
  congr 1
  change FaceWordBinding.readBits (FaceWordBinding.readBits _ (8*(1824*i)) (8*1824)) (8*(8*(192+f.val))) (8*8)=_
  rw [FaceWordBinding.nested _ _ _ _ _ (by omega),← Nat.mul_add];rfl

private theorem cutEdge (c : LocalCase) (f : Facet) (v : Level) (a : Axis) :
    let dir := FacePlan.bounds c.graph ⟨c.page.original,0,0,0,0⟩ c.i f
    FacePlan.axisOK dir (8 <<< v.val) (tilePos c f v) a (FaceTile.index (lane c f v) a)=true := by
  let idx := eAt c f a
  let addr := Routing.bytes c.page.original.address (126*c.i.val+18) 108
  have st := FaceBinning.startBin _ (edgeBand c.hull (edge_list (mesh c) (certified c)) idx).1
    (edgeBand c.hull (edge_list (mesh c) (certified c)) idx).2
  have iu := FaceQueue.intersects_levels _ _ c.cuts idx v st
  have size : ∀ v : Level,64/(8 <<< v.val)=step v := by decide +kernel
  dsimp only
  apply decide_eq_true
  have id : (eAt c f a).val = FaceGraph.edge (mesh c) (3*f.val+a.val) := (geomValues (certified c) 0 (oAt f a)).1
  let dir := FacePlan.bounds c.graph (⟨c.page.original,0,0,0,0⟩) c.i f
  have l : dir.low a=Routing.bytes addr (2*(eAt c f a).val) 1 := by
    change Routing.bytes addr (2*FaceGraph.edge (FaceGraph.row c.graph (Routing.bytes c.page.original.address (126*c.i.val) 4-c.graph.block.first)) (3*f.val+a.val)) 1 = _
    rw [c.graphIndex,Nat.add_sub_cancel_left,id];rfl
  have h : dir.high a=Routing.bytes addr (2*(eAt c f a).val+1) 1 := by
    change Routing.bytes addr (2*FaceGraph.edge (FaceGraph.row c.graph (Routing.bytes c.page.original.address (126*c.i.val) 4-c.graph.block.first)) (3*f.val+a.val)+1) 1 = _
    rw [c.graphIndex,Nat.add_sub_cancel_left,id];rfl
  let x := 8*FacePlan.origin (tilePos c f v) a + (FaceTile.index (lane c f v) a).val
  change max 2 (dir.low a)<(x+1)*(64/(8 <<< v.val)) ∧ x*(64/(8 <<< v.val))<dir.high a
  have equalIndex := FacePlan.coordinate_on (certified c) c.hull f v a
  dsimp only at equalIndex;rw [(pos_real c f v).1,(pos_real c f v).2] at equalIndex
  change FacePlan.origin (tilePos c f v) a*8+(FaceTile.index (lane c f v) a).val=_ at equalIndex
  rw [Nat.mul_comm _ 8] at equalIndex
  change x=axisBin (certified c) c.hull f v a at equalIndex
  rw [h,l,equalIndex,size];exact iu

theorem physicalFeasible (c : LocalCase) (f : Facet) (v : Level) {l : FaceTile.Layer} (model : FaceSparse.CellEstimate l v)
    (live : liveTest l v.val (tilePos c f v)=true) :
    let dir := FacePlan.bounds c.graph ⟨c.page.original,0,0,0,0⟩ c.i f
    (allowed (positiveBits v.val (tilePos c f v)) dir (8 <<< v.val) (tilePos c f v)).testBit (lane c f v).val=true := by
  apply (allowed_at ..).2
  exact ⟨(source_live live _).trans (decide_eq_true (from_grid c f v l model).active),cutEdge c f v⟩

theorem local_numeric (c : LocalCase) (f : Facet) (geometry : Layers) (p : LocalPacket c f geometry) :
    (minimum c f:ℝ)/2^36 ≤ price c f := by
  let i := c.i.val;let r := faceRecord p.original.plan i f;let dir := directory p.original.plan i f
  let ray := physicalRay (certified c) c.hull f
  have begin : ray.pos 0 = rootPos := starts .. 
  have cutEq : FacePlan.bounds p.original.graph p.original.plan i f = FacePlan.bounds c.graph ⟨c.page.original,0,0,0,0⟩ c.i f := by
    simp only [FacePlan.bounds,p.graph,p.source,i]
  have lim : depthFor (Routing.bytes p.original.plan.source.address (126*i+16) 1) <4 := by unfold depthFor;split_ifs <;> decide
  have feasible (t : Nat) (ht : t≤depthFor (Routing.bytes p.original.plan.source.address (126*i+16) 1)) :
      (allowed (positiveBits t (ray.pos t)) (FacePlan.bounds p.original.graph p.original.plan i f) (8 <<< t) (ray.pos t)).testBit (ray.cell t).val=true := by
    let v : Level := ⟨t,ht.trans_lt lim⟩
    have eq := pos_real c f v
    change ray.pos t=tilePos c f v ∧ ray.cell t=lane c f v at eq
    rw [cutEq,eq.1,eq.2]
    exact physicalFeasible c f v (geometry.model v) (p.live v ht)
  obtain ⟨t,ht,tag⟩ := location p.pass ray begin feasible
  let v : Level := ⟨t,ht.trans_lt lim⟩
  have eq := pos_real c f v
  change ray.pos t=tilePos c f v ∧ ray.cell t=lane c f v at eq
  change (unpack r dir t (ray.pos t)).priceMask.testBit (ray.cell t).val=true at tag
  rw [eq.1,eq.2] at tag
  obtain ⟨g,member,hit⟩ := FaceSparse.group_at tag
  have tested := FaceSparse.checked_tile (p.numerical v ht) tag
  rw [FaceSparse.selectedRun,FaceRoot.packGroups_eq,FaceEnum.packed_eq] at tested
  have source : FaceSparse.seed p.original i=rawSeed c := by simp only [FaceSparse.seed,rawSeed,p.graph,p.source,i]
  have lower : FaceSparse.fee p.original i f=minimum c f := by unfold FaceSparse.fee minimum;rw [p.source,fieldPage]
  have sizes : ∀ v : Level,(8 <<< v.val)=4*FaceBinning.sub v := by decide +kernel
  have size : (8 <<< t)=4*FaceBinning.sub v := sizes v
  rw [source,lower,size] at tested
  exact from_local_receipt c f v (geometry.data v) _ (geometry.model v) (aligned_of_check c _ f v p.lambda (p.lines v ht))
    (p.tile v) _ (p.columns v ht) tested (FaceTile.compactGroup g) (List.mem_map.mpr ⟨g,member,rfl⟩) ((FaceTile.inflate_bit _ _).trans hit)
def NumericReceiptsExcept (geometry : Layers) (solved : Nat → Prop) := ∀ c : LocalCase, ¬solved (mesh c).mask →
    ∀ f : Facet,Nonempty (LocalPacket c f geometry)
theorem numeric_bounds {geometry : Layers} {solved : Nat → Prop} (h : NumericReceiptsExcept geometry solved) : LocalFaceBoundsExcept solved :=
  fun c other f _ _ _ => (h c other f).elim (local_numeric c f geometry)
#print axioms numeric_bounds
#print axioms local_numeric
end
end T20.FaceRoute
