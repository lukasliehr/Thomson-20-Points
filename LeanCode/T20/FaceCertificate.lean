import T20.FaceRoutePackets
import Mathlib.Data.List.Nodup
namespace T20.FaceRoute
open Routing
noncomputable section
structure Part where
  source : FaceQueue.Batch
  graph : FaceGraph.Bank
  sheets : List FaceHybrid.Data
def PartOK (S : Sources) (p : Part) : Prop :=
  p.graph∈FaceGraph.banks ∧ p.graph.block=p.source.block ∧
  p.sheets.map (fun s => s.sparse.plan.source)=p.source.pages ∧
  ∀ s∈p.sheets, s.sparse.graph=p.graph ∧ PageChecks S s
def VerifiedArchive (S : Sources) (parts : List Part) :=
  parts.map Part.source=FaceQueue.batches ∧ ∀ p∈parts,PartOK S p
private theorem distinct_starts : (FaceGraph.banks.map (fun g => g.block.first)).Nodup := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in
  decide +kernel
private theorem same_graph {a b : FaceGraph.Bank} (ha : a∈FaceGraph.banks) (hb : b∈FaceGraph.banks) (eq : a.block=b.block) : a=b := by
  have node : FaceGraph.banks.Nodup := distinct_starts.of_map _
  have inject := (List.nodup_map_iff_inj_on node).mp distinct_starts
  exact inject a ha b hb (congrArg Routing.Block.first eq)
theorem all_local (S : Sources) (parts : List Part) (h : VerifiedArchive S parts) : LocalFaceBounds := by
  intro c f _ _ _
  have src : c.book.book∈FaceQueue.batches := by rw [←FaceRate.same_ledgers];exact List.mem_map.mpr ⟨_,c.bookMem,rfl⟩
  have ps : c.page.original∈c.book.book.pages := by rw [←(FaceRate.all_shapes _ c.bookMem).1];exact List.mem_map.mpr ⟨_,c.pageMem,rfl⟩
  have hhit : c.book.book∈parts.map Part.source := by rw [h.1];exact src
  obtain ⟨p,hp,matchBook⟩ := List.mem_map.mp hhit
  have part := h.2 p hp
  have gb := same_graph part.1 c.graphMem (part.2.1.trans (matchBook ▸ c.sameBlock.symm))
  have selected : c.page.original∈p.sheets.map (fun s => s.sparse.plan.source) := by rw [part.2.2.1,matchBook];exact ps
  obtain ⟨sheet,hm,eq⟩ := List.mem_map.mp selected
  have v := part.2.2.2 _ hm
  exact page_lower S ⟨eq,v.1.trans gb⟩ v.2 f
theorem face_from_archive (S : Sources) (parts : List Part) (verified : VerifiedArchive S parts) : ∀ r : CensusPosition,
    r.route=1 → r.mask≠FaceLeaf0.mask → ∀ Y : Config,admissible Y → stationary Y →
    CaseGeometry.Hull r.mask Y → lowEnergy Y → False := face (all_local S parts verified)
#print axioms face_from_archive
end
end T20.FaceRoute
