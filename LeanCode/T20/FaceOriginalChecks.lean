import T20.FacePartialArchive
namespace T20.FaceRoute
open Routing
noncomputable section
/-- Bind proposed numerical words to the original graph and page before checking them. -/
def bindPage (g : FaceGraph.Bank) (p : FaceQueue.Page) (w : FaceHybrid.Data) : FaceHybrid.Data where
  sparse := {w.sparse with graph:=g,plan:={w.sparse.plan with source:=p}}
  root := {w.root with graph:=g,data:={w.root.data with source:=p}}
/-- Each original census page has a numerical receipt in the supplied physical tables. -/
def OriginalPageChecks (S : Sources) : Prop :=
  ∀ g∈FaceGraph.banks,∀ b∈FaceQueue.batches,g.block=b.block → ∀ p∈b.pages,
    ∃ w : FaceHybrid.Data,PageChecks S (bindPage g p w)
theorem original_members (c : LocalCase) :
    c.book.book∈FaceQueue.batches ∧ c.page.original∈c.book.book.pages := by
  constructor
  · rw [←FaceRate.same_ledgers];exact List.mem_map.mpr ⟨_,c.bookMem,rfl⟩
  · rw [←(FaceRate.all_shapes _ c.bookMem).1];exact List.mem_map.mpr ⟨_,c.pageMem,rfl⟩
theorem face_from_original_checks (S : Sources) (checked : OriginalPageChecks S) :
    ∀ r : CensusPosition,r.route=1 → r.mask≠FaceLeaf0.mask → ∀ Y : Config,admissible Y → stationary Y →
    CaseGeometry.Hull r.mask Y → lowEnergy Y → False := by
  apply face
  intro c f _ _ _
  have original := original_members c
  obtain ⟨w,ok⟩ := checked c.graph c.graphMem c.book.book original.1 c.sameBlock c.page.original original.2
  exact page_lower S (p:=bindPage c.graph c.page.original w) ⟨rfl,rfl⟩ ok f
/-- Page-local grids may stop at the maximum level named by the original leaf headers. -/
def ScopedOriginalPageChecks : Prop :=
  ∀ g∈FaceGraph.banks,∀ b∈FaceQueue.batches,g.block=b.block → ∀ p∈b.pages,
    ∃ (surface : Scoped.Geometry) (w : FaceHybrid.Data),Scoped.Checks surface.panel (bindPage g p w) ∧
      ∀ i : Fin p.size,FacePlan.depthFor (bytes p.address (126*i.val+16) 1) ≤ surface.maxDepth
theorem face_from_scoped_original_checks (checked : ScopedOriginalPageChecks) :
    ∀ r : CensusPosition,r.route=1 → r.mask≠FaceLeaf0.mask → ∀ Y : Config,admissible Y → stationary Y →
    CaseGeometry.Hull r.mask Y → lowEnergy Y → False := by
  apply face
  intro c f _ _ _
  have original := original_members c
  obtain ⟨S,w,ok,maxDepth⟩ := checked c.graph c.graphMem c.book.book original.1 c.sameBlock c.page.original original.2
  exact Scoped.page_lower S (p:=bindPage c.graph c.page.original w) ⟨rfl,rfl⟩ ok (maxDepth c.i) f
#print axioms face_from_original_checks
#print axioms face_from_scoped_original_checks
end
end T20.FaceRoute
