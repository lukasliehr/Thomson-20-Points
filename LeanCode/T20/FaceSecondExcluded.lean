import T20.FaceSecondCover
namespace T20.FaceSecond
open Finset FaceRoute FaceGraph FaceBinning FaceTile.Leaf00001 FaceQueue
noncomputable section
theorem face_bound (Y : Config) (hy : admissible Y) (h : CaseGeometry.Hull mask Y) (f : Facet) :
    let c := item Y hy h
    (minimum c f:ℝ)/2^36 ≤ price c f := by
  let c := item Y hy h
  obtain ⟨v,hv,good⟩ := marked Y hy h f
  let n := 4*sub v;let b := localBin c f v
  change mark f n (b 0) (b 1) (b 2)=true at good
  obtain ⟨r,hr,flags⟩ := List.any_eq_true.mp good
  simp only [Bool.and_eq_true_iff,beq_iff_eq,List.any_eq_true] at flags
  obtain ⟨⟨⟨⟨⟨level,which⟩,ex⟩,ey⟩,ez⟩,g,hg,sel⟩ := flags
  have loc : r.loc = tilePos c f v := by
    change r.loc = ⟨(b 0).val/8,(b 1).val/8,(b 2).val/8⟩
    rw [←ex,←ey,←ez]
  have src := bound_all f r hr
  have ck := tile_checks f r hr
  change FaceTile.Columns r.bank (FaceTile.original (table r.level) r.loc) at src
  change FaceTile.run (face r.which r.level r.loc) (FaceTile.decode r.bank FaceTile.stripes) r.groups=true at ck
  rw [level,loc] at src
  rw [level,which,loc] at ck
  have model : FaceSparse.CellEstimate (table n) v := by
    fin_cases v
    · exact FaceSparse.model8
    · exact FaceSparse.model16
    · contradiction
    · contradiction
  exact from_local_receipt c f v (table n) _ model (aligned Y hy h f v hv) r.bank r.groups src ck g hg sel

/-- The second original face-routed census graph has no physically admissible spherical
hull below the strict energy ceiling. Its sole original leaf is at byte offset 1558. -/
theorem excluded (Y : Config) (hy : admissible Y) (h : CaseGeometry.Hull mask Y) :
    (150881568334:ℝ)/10^9 < energy Y := by
  let c := item Y hy h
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
  exact exclude_from_faces bookIn c.page.original pageIn c.i (certified c) word Y hy h
    (Prices.all_nonedge_checks c.book.book bookIn _ pageIn c.i) (transfer c) (dihedral c) positive (face_bound Y hy h)
#print axioms excluded
end
end T20.FaceSecond
