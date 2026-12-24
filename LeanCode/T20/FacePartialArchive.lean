import T20.FaceScopedPage
namespace T20.FaceRoute.Scoped
open FaceGraph FaceBinning FacePlan Routing
noncomputable section
/-- A completed original sheet and the physical grid levels used by all its leaves. -/
structure Receipt where
  sheet : FaceHybrid.Data
  surface : Geometry
  checks : Checks surface.panel sheet
  grid : ∀ i : Fin sheet.sparse.plan.source.size,
    depthFor (bytes sheet.sparse.plan.source.address (126*i.val+16) 1) ≤ surface.maxDepth
def ofFull (S : Sources) : Geometry where
  maxDepth := 3
  data := S.data
  model v _ := S.model v
  panel := S.panel
  stage := S.stage
  startX := S.startX
  columns v _ := S.columns v
  live v _ := S.live v
def Covers (archive : List Receipt) (c : LocalCase) := ∃ r∈archive,Association c r.sheet
theorem local_of_covered {archive : List Receipt} {c : LocalCase} (h : Covers archive c) (f : Facet) :
    (minimum c f:ℝ)/2^36 ≤ price c f := by
  obtain ⟨r,_,key⟩ := h
  let i : Fin r.sheet.sparse.plan.source.size := ⟨c.i.val,by rw [key.source];exact c.i.isLt⟩
  exact page_lower r.surface key r.checks (r.grid i) f
open Finset FaceQueue in
theorem energy_for_case (c : LocalCase) (bounds : ∀ f,(minimum c f:ℝ)/2^36 ≤ price c f) :
    (150881568334:ℝ)/10^9 < energy c.Y := by
  have bookIn : c.book.book∈batches := by rw [←FaceRate.same_ledgers];exact List.mem_map.mpr ⟨_,c.bookMem,rfl⟩
  have pageIn : c.page.original∈c.book.book.pages := by
    rw [← (FaceRate.all_shapes _ c.bookMem).1];exact List.mem_map.mpr ⟨_,c.pageMem,rfl⟩
  have word : (mesh c).mask = recordMask c.book.book.block c.page.original c.i := by
    unfold recordMask;rw [c.graphIndex,←c.sameBlock,Nat.add_sub_cancel_left];rfl
  have positive (e : E) : 0 ≤ dihedral c e := by
    have upper := (FaceBinning.edgeBand c.hull (edge_list (mesh c) (certified c)) e).2
    change edgeProduct (mesh c) c.Y e ≤ 389/500 at upper
    apply sum_nonneg;intro k _
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by exact_mod_cast (le_max_left (0:ℤ) _))
    exact pow_nonneg (div_nonneg (by linarith only [upper]) (by norm_num)) _
  exact exclude_from_faces bookIn c.page.original pageIn c.i (certified c) word c.Y c.admiss c.hull
    (Prices.all_nonedge_checks c.book.book bookIn _ pageIn c.i) (transfer c) (dihedral c) positive bounds
theorem energy_of_covered {archive : List Receipt} {c : LocalCase} (h : Covers archive c) :
    (150881568334:ℝ)/10^9 < energy c.Y := energy_for_case c (local_of_covered h)
theorem face_with_receipts {solved : Nat → Prop} (archive : List Receipt)
    (remainder : ∀ c : LocalCase,¬solved (mesh c).mask → ¬Covers archive c →
      ∀ (f : Facet) (l j : Nat),Reached c f l j → (minimum c f:ℝ)/2^36 ≤ price c f) :
    ∀ r : CensusPosition, r.route=1 → r.mask≠FaceLeaf0.mask → ¬solved r.mask → ∀ Y : Config,
      admissible Y → stationary Y → CaseGeometry.Hull r.mask Y → lowEnergy Y → False := by
  apply face_except
  intro c remaining f l j path
  by_cases h : Covers archive c
  · exact local_of_covered h f
  · exact remainder c remaining h f l j path
#print axioms face_with_receipts
end
end T20.FaceRoute.Scoped
