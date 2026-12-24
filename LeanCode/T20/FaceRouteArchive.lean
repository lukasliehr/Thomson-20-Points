import T20.FaceHybrid
import T20.FaceRouteSelection
import T20.FaceRouteLambda
import T20.FaceGridModel8
namespace T20.FaceRoute
open FaceSparse FaceGraph FaceTile FaceBinning FacePlan
noncomputable section
structure PageChecks (S : Sources) (p : FaceHybrid.Data) : Prop where
  source : p.root.data.source=p.sparse.plan.source
  graph : p.root.graph=p.sparse.graph
  path : ∀ (i : Fin p.sparse.plan.source.size) (f : Facet),pass p.sparse.graph p.sparse.plan i f=true
  root : ∀ (i : Fin p.sparse.plan.source.size) (f : Facet), FaceRoot.verify p.root i f=true
  link : ∀ (i : Fin p.sparse.plan.source.size) (f : Facet),FaceHybrid.linked p i f=true
  lines : ∀ (i : Fin p.sparse.plan.source.size) (v : Level),FaceBanks.perLeaf p.sparse i v=true
  numerical : ∀ (i : Fin p.sparse.plan.source.size) (v : Level),v.val≠0 →
    v.val≤depthFor (Routing.bytes p.sparse.plan.source.address (126*i.val+16) 1) →
    ∀ x, pageCheck p.sparse (S.panel v x) i=true
structure Association (c : LocalCase) (p : FaceHybrid.Data) : Prop where
  source : p.sparse.plan.source=c.page.original
  graph : p.sparse.graph=c.graph

private theorem raw_matches {c : LocalCase} {p : FaceHybrid.Data} (h : Association c p) :
    FaceSparse.seed p.sparse c.i=rawSeed c := by simp only [FaceSparse.seed,rawSeed,h.graph,h.source]
private theorem fee_matches {c : LocalCase} {p : FaceHybrid.Data} (h : Association c p) (f : Facet) :
    FaceSparse.fee p.sparse c.i f=minimum c f := by unfold FaceSparse.fee minimum;rw [h.source,fieldPage]
private theorem cut_matches {c : LocalCase} {p : FaceHybrid.Data} (h : Association c p) (f : Facet) :
    FacePlan.bounds p.sparse.graph p.sparse.plan c.i f=FacePlan.bounds c.graph ⟨c.page.original,0,0,0,0⟩ c.i f := by
  simp only [FacePlan.bounds,h.graph,h.source]

theorem a_tile {c : LocalCase} {p : FaceHybrid.Data} (S : Sources) (h : Association c p) (checks : PageChecks S p) (f : Facet) :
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
    exact physicalFeasible c f v (S.model v) (actual_live S c f v)
  obtain ⟨t,ht,tag⟩ := location (checks.path i f) ray begin feas
  let v : Level := ⟨t,ht.trans_lt limit⟩
  have eq := pos_real c f v
  change ray.pos t=tilePos c f v ∧ ray.cell t=lane c f v at eq
  exact ⟨v,ht,by simpa only [← eq.1,← eq.2] using tag⟩
end
end T20.FaceRoute
