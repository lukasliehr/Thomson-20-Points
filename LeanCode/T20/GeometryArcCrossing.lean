import T20.GeometryArcPath
open Set Metric Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.CaseGeometry.ArcPath

theorem chord_ne_zero {x y : V} (hx : ‖x‖=1) (hy : ‖y‖=1) (ht : 0<⟪x,y⟫)
    {v : V} (h : v∈segment ℝ x y) : v≠0 := by
  obtain ⟨a,b,ha,hb,hs,rfl⟩ := h
  intro zero
  have hz := congrArg (fun w:V=>⟪x+y,w⟫) zero
  simp only [inner_add_right,real_inner_smul_right, inner_add_left,real_inner_self_eq_norm_sq,
    hx,hy,one_pow,real_inner_comm x y,inner_zero_right] at hz
  linarith only [hz,hs,congrArg (· * ⟪x,y⟫) hs,ht]

def patchFamily (Y : Config) (T : Finset (Finset Label)) := ⋃ s ∈ T, patch Y s

theorem crossing_patches {Y : Config} (F : Faceted Y) (ha : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀n : V, ‖n‖=1 → ∃i,h<⟪n,Y i⟫) {i j : Label} (ij : i≠j) (miss : adjacent F.mask i j=false)
    (short : 0<⟪Y i,Y j⟫) :
    ∃ s∈F.tiles, ∃ t∈F.tiles, i∈s ∧ i∉t ∧ j∉s ∧
      ∃ v∈segment ℝ (Y i) (Y j), ∃ z∈geomCell Y (s∩t), normRay z=normRay v := by
  classical
  let L := F.tiles.filter (fun s => i∈s)
  let R := F.tiles.filter (fun s => i∉s)
  have Lc : IsClosed (patchFamily Y L) := isClosed_biUnion_finset fun s hs => patch_closed F hh cap (mem_filter.mp hs).1
  have Rc : IsClosed (patchFamily Y R) := isClosed_biUnion_finset fun s hs => patch_closed F hh cap (mem_filter.mp hs).1
  let D := normRay '' segment ℝ (Y i) (Y j)
  have pc : IsPreconnected D := (convex_segment (Y i) (Y j)).isPreconnected.image normRay
    (ray_continuous (fun _ h => chord_ne_zero (ha.2 i) (ha.2 j) short h))
  have no (s : Finset Label) (t : s∈F.tiles) (h₁ : i∈s) : j∉s := fun hj =>
    Bool.noConfusion (miss.symm.trans ((F.edge ..).mpr ⟨ij,s,t,h₁,hj⟩))
  have inside (x : V) (hx : x∈D) : x∈patchFamily Y L ∪ patchFamily Y R := by
    obtain ⟨v,hv,rfl⟩ := hx
    obtain ⟨s,hs,p⟩ := sphere_covered F ha hh cap (unit_ray (chord_ne_zero (ha.2 _) (ha.2 _) short hv))
    by_cases hi : i∈s
    · exact Or.inl (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨mem_filter.mpr ⟨hs,hi⟩,p⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨mem_filter.mpr ⟨hs,hi⟩,p⟩⟩)
  have ends (p : Label) (hp : Y p∈segment ℝ (Y i) (Y j)) : Y p∈D :=
    ⟨_,hp,by simp [normRay,ha.2]⟩
  obtain ⟨a,at',ia⟩ := F.vertex_tile ha hh cap i
  obtain ⟨b,bt,jb⟩ := F.vertex_tile ha hh cap j
  have lp : (D ∩ patchFamily Y L).Nonempty := ⟨Y i,ends _ (left_mem_segment ..),
    mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨mem_filter.mpr ⟨at',ia⟩,(patch_label F ha hh cap at' i).mpr ia⟩⟩⟩
  have rp : (D ∩ patchFamily Y R).Nonempty := ⟨Y j,ends _ (right_mem_segment ..),
    mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨mem_filter.mpr ⟨bt,fun ib => no b bt ib jb⟩,(patch_label F ha hh cap bt j).mpr jb⟩⟩⟩
  obtain ⟨x,hx,ls,rs⟩ := isPreconnected_closed_iff.mp pc _ _ Lc Rc (fun x hx=>inside x hx) lp rp
  obtain ⟨s,sl,ps⟩ := by simpa only [patchFamily,mem_iUnion,exists_prop] using ls
  obtain ⟨t,tr,pt⟩ := by simpa only [patchFamily,mem_iUnion,exists_prop] using rs
  obtain ⟨st,si⟩ := mem_filter.mp sl
  obtain ⟨tt,ti⟩ := mem_filter.mp tr
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨z,hz,eq⟩ := patch_join F ha hh cap st tt ps pt
  exact ⟨s,st,t,tt,si,ti,no s st si,v,hv,z,hz,eq⟩

end T20.CaseGeometry.ArcPath
