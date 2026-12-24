import T20.FaceRouteArchive
namespace T20.FaceRoute
open FaceTile FaceGraph FaceBinning FacePlan Routing Finset
noncomputable section
private theorem rootSeed {S c p} (h : Association c p) (ok : PageChecks S p) :
    FaceRoot.atSeed p.root.graph p.root.data c.i=rawSeed c := by
  simp only [FaceRoot.atSeed,FaceRoot.graphIndex,rawSeed,ok.source,ok.graph,h.graph,h.source]
private theorem rootFee {S c p} (h : Association c p) (ok : PageChecks S p) (f : Facet) :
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

private theorem rootFaceAligned {S c p} (h : Association c p) (ok : PageChecks S p) (f : Facet) :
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

theorem page_lower {c : LocalCase} {p : FaceHybrid.Data} (S : Sources) (h : Association c p)
    (ok : PageChecks S p) (f : Facet) : (minimum c f:ℝ)/2^36 ≤ price c f := by
  let i : Fin p.sparse.plan.source.size := ⟨c.i.val,by rw [h.source];exact c.i.isLt⟩
  obtain ⟨v,depth,hit⟩ := a_tile S h ok f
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
    exact from_local_receipt c f v _ _ (S.model v) (aligned_of_check c _ f v (original_nonnegative c) line)
      (payload S c f v) _ (real_columns S c f v) success (FaceTile.compactGroup g) (List.mem_map.mpr ⟨g,mem,rfl⟩)
      ((FaceTile.inflate_bit _ _).trans sel)
#print axioms page_lower
end
end T20.FaceRoute
