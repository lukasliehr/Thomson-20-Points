import T20.FaceRoutePackets
namespace T20.FaceRoute.Scoped
open FaceGraph FaceBinning FacePlan FaceTile Routing Finset
noncomputable section
abbrev Panels := (v : Level) → Fin (1 <<< v.val) → FaceSparse.Panel
/-- Only cells through the sheet's certified depth require physical table semantics. -/
structure Geometry where
  maxDepth : Nat
  data : Level → Layer
  model : ∀ (v : Level),v.val ≤ maxDepth → FaceSparse.CellEstimate (data v) v
  panel : Panels
  stage : ∀ v x,(panel v x).d=v.val
  startX : ∀ v x,(panel v x).x=x.val
  columns : ∀ (v : Level),v.val ≤ maxDepth → ∀ x (k : Fin ((1 <<< v.val)*(1 <<< v.val))),Columns ((panel v x).payload k.val) (original (data v) (FaceSparse.pos (panel v x) k.val))
  live : ∀ (v : Level),v.val ≤ maxDepth → ∀ (x y z : Fin (1 <<< v.val)),liveTest (data v) v.val ⟨x.val,y.val,z.val⟩=true
def planeAt (S : Geometry) (c : LocalCase) (f : Facet) (v : Level) :=
  S.panel v ⟨(tilePos c f v).x,(posBounds c f v).1⟩
theorem actual_pos (S : Geometry) (c : LocalCase) (f : Facet) (v : Level) :
    FaceSparse.pos (planeAt S c f v) (yz c f v)=tilePos c f v := by
  let t := tilePos c f v
  have width : FaceSparse.width (planeAt S c f v)=1 <<< v.val := by rw [FaceSparse.width,planeAt,S.stage]
  have xx : (planeAt S c f v).x=t.x := S.startX v _
  have hz := (posBounds c f v).2.2
  have pos : 0 < (1 <<< v.val : Nat) := by rw [Nat.one_shiftLeft];positivity
  rw [FaceSparse.pos,width,xx,yz,Nat.mul_comm (tilePos c f v).y (1 <<< v.val),Nat.mul_add_div pos,Nat.div_eq_of_lt hz,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hz]
def payload (S : Geometry) (c : LocalCase) (f : Facet) (v : Level) := (planeAt S c f v).payload (yz c f v)
theorem real_columns (S : Geometry) (c : LocalCase) (f : Facet) (v : Level) (hv : v.val≤S.maxDepth) :
    FaceTile.Columns (payload S c f v) (FaceTile.original (S.data v) (tilePos c f v)) := by
  have h := S.columns v hv ⟨_,(posBounds c f v).1⟩ ⟨_,insideYZ c f v⟩
  change FaceTile.Columns (payload S c f v) (FaceTile.original _ (FaceSparse.pos (planeAt S c f v) (yz c f v))) at h
  rwa [actual_pos] at h
theorem actual_live (S : Geometry) (c : LocalCase) (f : Facet) (v : Level) (hv : v.val≤S.maxDepth) :
    liveTest (S.data v) v.val (tilePos c f v)=true := by
  have h := posBounds c f v;exact S.live v hv ⟨_,h.1⟩ ⟨_,h.2.1⟩ ⟨_,h.2.2⟩

open FaceSparse
structure Checks (P : Panels) (p : FaceHybrid.Data) : Prop where
  source : p.root.data.source=p.sparse.plan.source
  graph : p.root.graph=p.sparse.graph
  path : ∀ (i : Fin p.sparse.plan.source.size) (f : Facet),pass p.sparse.graph p.sparse.plan i f=true
  root : ∀ (i : Fin p.sparse.plan.source.size) (f : Facet), FaceRoot.verify p.root i f=true
  link : ∀ (i : Fin p.sparse.plan.source.size) (f : Facet),FaceHybrid.linked p i f=true
  lines : ∀ (i : Fin p.sparse.plan.source.size) (v : Level),FaceBanks.perLeaf p.sparse i v=true
  numerical : ∀ (i : Fin p.sparse.plan.source.size) (v : Level),v.val≠0 →
    v.val≤depthFor (Routing.bytes p.sparse.plan.source.address (126*i.val+16) 1) →
    ∀ x, pageCheck p.sparse (P v x) i=true
theorem toGlobal {S : FaceRoute.Sources} {p} (h : Checks S.panel p) : FaceRoute.PageChecks S p :=
  ⟨h.source,h.graph,h.path,h.root,h.link,h.lines,h.numerical⟩
def fits (c : LocalCase) (p : FaceHybrid.Data) (S : Geometry) := depthFor (Routing.bytes p.sparse.plan.source.address (126*c.i.val+16) 1)≤S.maxDepth
private theorem cut_matches {c : LocalCase} {p : FaceHybrid.Data} (h : Association c p) (f : Facet) :
    FacePlan.bounds p.sparse.graph p.sparse.plan c.i f=FacePlan.bounds c.graph ⟨c.page.original,0,0,0,0⟩ c.i f := by
  simp only [FacePlan.bounds,h.graph,h.source]

theorem a_tile {c : LocalCase} {p : FaceHybrid.Data} (S : Geometry) (h : Association c p) (checks : Checks S.panel p) (enough : fits c p S) (f : Facet) :
    ∃ v : Level, v.val≤depthFor (Routing.bytes p.sparse.plan.source.address (126*c.i.val+16) 1) ∧
    (unpack (faceRecord p.sparse.plan c.i f) (directory p.sparse.plan c.i f) v.val (tilePos c f v)).priceMask.testBit (lane c f v).val=true := by
  let ray := physicalRay (certified c) c.hull f
  have begin : ray.pos 0=rootPos := starts ..
  have limit : depthFor (Routing.bytes p.sparse.plan.source.address (126*c.i.val+16) 1)<4 := by unfold depthFor;split_ifs <;> decide
  let i : Fin p.sparse.plan.source.size := ⟨c.i.val,by rw [h.source];exact c.i.isLt⟩
  have feas (t) (ht : t≤depthFor (Routing.bytes p.sparse.plan.source.address (126*c.i.val+16) 1)) :
      (allowed (positiveBits t (ray.pos t)) (FacePlan.bounds p.sparse.graph p.sparse.plan c.i f) (8 <<< t) (ray.pos t)).testBit (ray.cell t).val=true := by
    let v : Level := ⟨t,ht.trans_lt limit⟩
    have eq := pos_real c f v
    change ray.pos t=tilePos c f v ∧ ray.cell t=lane c f v at eq
    rw [cut_matches h f,eq.1,eq.2]
    exact physicalFeasible c f v (S.model v (ht.trans enough)) (actual_live S c f v (ht.trans enough))
  obtain ⟨t,ht,tag⟩ := location (checks.path i f) ray begin feas
  let v : Level := ⟨t,ht.trans_lt limit⟩
  have eq := pos_real c f v
  change ray.pos t=tilePos c f v ∧ ray.cell t=lane c f v at eq
  exact ⟨v,ht,by simpa only [← eq.1,← eq.2] using tag⟩

private theorem rootSeed {S c p} (h : Association c p) (ok : Checks S p) :
    FaceRoot.atSeed p.root.graph p.root.data c.i=rawSeed c := by
  simp only [FaceRoot.atSeed,FaceRoot.graphIndex,rawSeed,ok.source,ok.graph,h.graph,h.source]
private theorem rootFee {S c p} (h : Association c p) (ok : Checks S p) (f : Facet) :
    FaceRoot.fee p.root.data c.i f=minimum c f := by rw [FaceRoot.fee,ok.source,h.source,minimum,fieldPage]
private theorem sparseFee {c p} (h : Association c p) (f : Facet) : FaceSparse.fee p.sparse c.i f=minimum c f := by
  rw [FaceSparse.fee,h.source,minimum,fieldPage]
private theorem seed_eq {c p} (h : Association c p) : FaceSparse.seed p.sparse c.i=rawSeed c := by
  simp only [FaceSparse.seed,rawSeed,h.graph,h.source]
private theorem at_root (c : LocalCase) (f : Facet) : tilePos c f 0=rootPos :=
  (pos_real c f 0).1.symm.trans (starts ..)
private theorem rootIndex (c : LocalCase) (f : Facet) (a : FaceGraph.Axis) : (FaceTile.index (lane c f 0) a).val = axisBin (certified c) c.hull f 0 a := by
  have e := coordinate_on (certified c) c.hull f 0 a
  dsimp only at e;rw [(pos_real c f 0).1,(pos_real c f 0).2,at_root] at e
  simpa [FaceTile.cubeIndex,rootPos] using e

private theorem rootFaceAligned {S c p} (h : Association c p) (ok : Checks S p) (f : Facet) :
    Aligned c f 0 (FaceRoot.inputFace (FaceRoot.profile p.root.data c.i f) (FaceRoot.fee p.root.data c.i f)) := by
  let i : Fin p.sparse.plan.source.size := ⟨c.i.val,by rw [h.source];exact c.i.isLt⟩
  have ch := ok.root i f
  simp only [FaceRoot.verify,Bool.and_eq_true_iff] at ch
  have fields := FaceRoot.source_fields ch.1.2
  have angles := of_decide_eq_true fields.1
  have same : FaceRoot.atSeed p.root.graph p.root.data i =rawSeed c := rootSeed h ok
  constructor
  · exact rootFee h ok f
  · intro a;have m := angles.1 a;rw [same,face_vertices] at m;exact m
  · intro k
    have data := angles.2 k
    let a := Fin.ofNat 3 (k.val/4)
    have val : a.val=k.val/4 := Nat.mod_eq_of_lt (by have := k.isLt;omega)
    have id : FaceTile.edgeId (rawSeed c) f (k.val/4)=(eAt c f a).val := by simpa only [eAt,val] using face_edge c f a
    dsimp only at data
    rw [same,id] at data
    change _=max 0 (FaceTile.weight (rawSeed c) (736+4*(eAt c f a).val+k.val%4))
    exact data.2.2.trans (max_eq_right data.1).symm
  · intro a j
    let q := FaceTile.index (lane c f 0) a
    have max : edgeKnot 0 (axisBin (certified c) c.hull f 0 a)=Fin.ofNat 120 q.val := by
      rw [←rootIndex c f a]; unfold edgeKnot; rw [show 4*sub 0-8=0 by decide,Nat.zero_add]
    have ct := FaceRoot.endpoint_controls ch.1.2 a q j
    dsimp only at ct
    rw [same] at ct
    change _ ≤ 6*((∑ k : Fin 11, zVal c f a k*FaceEdge.stored (edgeKnot 0 (axisBin (certified c) c.hull f 0 a)) j k)-FaceControl.loss (zVal c f a))
    rw [max]
    exact ct

theorem page_lower {c : LocalCase} {p : FaceHybrid.Data} (S : Geometry) (h : Association c p)
    (ok : Checks S.panel p) (enough : fits c p S) (f : Facet) : (minimum c f:ℝ)/2^36 ≤ price c f := by
  let i : Fin p.sparse.plan.source.size := ⟨c.i.val,by rw [h.source];exact c.i.isLt⟩
  obtain ⟨v,depth,hit⟩ := a_tile S h ok enough f
  by_cases root : v.val=0
  · have vv : v=0 := Fin.ext root
    subst v
    have t := at_root c f
    rw [t] at hit
    have live : (FaceHybrid.rootMask p i f).testBit (lane c f 0).val=true := hit
    obtain ⟨g,m,sel⟩ := FaceHybrid.root_bit (ok.link i f) _ live
    have ch := ok.root i f
    simp only [FaceRoot.verify,Bool.and_eq_true_iff] at ch
    let profile := FaceRoot.inputFace (FaceRoot.profile p.root.data i f) (FaceRoot.fee p.root.data i f)
    have rr := FaceRoot.run_of_check ch.1.1
    have bind : FaceTile.Columns bankN8X0Y0Z0 (FaceTile.original layer8 (tilePos c f 0)) := by rw [t];exact boundN8X0Y0Z0
    exact from_local_receipt c f 0 layer8 profile FaceSparse.model8 (rootFaceAligned h ok f) _ _ bind rr
      (FaceTile.compactGroup g) (List.mem_map.mpr ⟨g,m,rfl⟩) ((FaceTile.inflate_bit _ _).trans sel)
  · let t := tilePos c f v
    let n := 4*FaceBinning.sub v
    let pane := planeAt S c f v
    have d : pane.d=v.val := S.stage v _
    have sz : (8:Nat) <<< pane.d=n := by
      have sizes : ∀ x : Level,8 <<< x.val=4*FaceBinning.sub x := by decide +kernel
      rw [d]; exact sizes v
    have depthS : v.val≤FacePlan.depthFor (FaceSparse.seed p.sparse i).grid := depth
    have arr := ok.numerical i v root depth ⟨t.x,(posBounds c f v).1⟩
    have numeric :=  (FaceSparse.pageCheck_iff ..).mp arr f
    have force {α} (x : Nat) (g : Nat → α) : CAP.frcN x g=g x := rfl
    simp only [FaceSparse.checkedFace,force,Pair.forceInt_eq] at numeric
    change FaceSparse.allTiles pane (FaceSparse.seed p.sparse i) (FaceSparse.leafLines p.sparse i) (FaceSparse.fee p.sparse i f) f
      (faceRecord p.sparse.plan i f) (directory p.sparse.plan i f)=true at numeric
    let j := yz c f v
    have width : FaceSparse.width pane=1 <<< v.val := by rw [FaceSparse.width,d]
    have hj : j<FaceSparse.width pane*FaceSparse.width pane := by rw [width];exact insideYZ c f v
    have actual := FaceSparse.allTiles_sound numeric (d ▸ depthS) j hj
    have pos : FaceSparse.pos pane j=t := actual_pos S c f v
    rw [d,pos] at actual
    obtain ⟨g,mem,sel⟩ := FaceSparse.group_at hit
    have success := FaceSparse.checked_tile actual hit
    rw [FaceSparse.selectedRun,FaceRoot.packGroups_eq,FaceEnum.packed_eq] at success
    have seed : FaceSparse.seed p.sparse i=rawSeed c := seed_eq h
    have fee : FaceSparse.fee p.sparse i f=minimum c f := sparseFee h f
    rw [seed,fee,show (8:Nat) <<< v.val=n from d ▸ sz] at success
    have line := FaceSparse.lines_checked p.sparse i v (ok.lines i v) depthS f
    rw [seed] at line
    exact from_local_receipt c f v _ _ (S.model v (depth.trans enough)) (aligned_of_check c _ f v (original_nonnegative c) line)
      (payload S c f v) _ (real_columns S c f v (depth.trans enough)) success (FaceTile.compactGroup g) (List.mem_map.mpr ⟨g,mem,rfl⟩)
      ((FaceTile.inflate_bit _ _).trans sel)
#print axioms page_lower
end
end T20.FaceRoute.Scoped
