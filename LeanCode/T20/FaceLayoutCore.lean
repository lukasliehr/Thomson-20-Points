import T20.FaceArchiveJoin
namespace T20.FaceRoute
open Routing
noncomputable section
def PartLayout (p : Part) := p.graph∈FaceGraph.banks ∧ p.graph.block=p.source.block ∧
  p.sheets.map (fun s => s.sparse.plan.source)=p.source.pages ∧ ∀ s∈p.sheets,s.sparse.graph=p.graph
def ArchiveLayout (parts : List Part) := parts.map Part.source=FaceQueue.batches ∧ ∀ p∈parts,PartLayout p
def AllPageChecks (S : Sources) (parts : List Part) := ∀ p∈parts,∀ sheet∈p.sheets,PageChecks S sheet
theorem routed_from_layout (S : Sources) (parts : List Part) (layout : ArchiveLayout parts)
    (checks : AllPageChecks S parts) : ∀ r : CensusPosition,r.route=1 → r.mask≠FaceLeaf0.mask → ∀ Y : Config,
    admissible Y → stationary Y → CaseGeometry.Hull r.mask Y → lowEnergy Y → False := by
  apply face_from_archive S parts
  refine ⟨layout.1,fun p member => ?_⟩
  have valid := layout.2 p member
  exact ⟨valid.1,valid.2.1,valid.2.2.1,fun s hm => ⟨valid.2.2.2 s hm,checks p member s hm⟩⟩
theorem everyNil {α} (P : α → Prop) : ∀ x∈([] : List α),P x := by simp
theorem everyCons {α} {P : α → Prop} {a : α} {xs} (first : P a) (rest : ∀ x∈xs,P x) : ∀ x∈a::xs,P x := by
  intro x h;rcases List.mem_cons.mp h with rfl|m;exact first;exact rest x m
theorem everyAppend {α} {P : α → Prop} {as bs : List α} (a : ∀ x∈as,P x) (b : ∀ x∈bs,P x) : ∀ x∈as++bs,P x := by
  intro x h;exact (List.mem_append.mp h).elim (a x) (b x)
end
end T20.FaceRoute
