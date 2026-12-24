import T20.GeometryArcCrossing
import T20.GeometryProjectedAngles
open Set Metric Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.CaseGeometry.ArcPath

theorem long_ne_zero {x y : V} (hx : ‖x‖=1) (hy : ‖y‖=1) (ht : -1<⟪x,y⟫)
    {v : V} (h : v∈segment ℝ x y) : v≠0 := by
  obtain ⟨a,b,ha,hb,hs,rfl⟩ := h
  intro zero
  have hz := congrArg (fun w:V=>⟪x+y,w⟫) zero
  simp only [inner_add_right,real_inner_smul_right, inner_add_left,real_inner_self_eq_norm_sq,
    hx,hy,one_pow,real_inner_comm x y,inner_zero_right] at hz
  linarith only [hz,hs,congrArg (· * ⟪x,y⟫) hs,ht]

theorem long_patches {Y : Config} (F : Faceted Y) (ha : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀n : V, ‖n‖=1 → ∃i,h<⟪n,Y i⟫) {i j : Label} (ij : i≠j) (miss : adjacent F.mask i j=false)
    (short : -1<⟪Y i,Y j⟫) :
    ∃ s∈F.tiles, ∃ t∈F.tiles, i∈s ∧ i∉t ∧ j∉s ∧
      ∃ v∈segment ℝ (Y i) (Y j), ∃ z∈geomCell Y (s∩t), normRay z=normRay v := by
  classical
  let L := F.tiles.filter (fun s => i∈s)
  let R := F.tiles.filter (fun s => i∉s)
  have Lc : IsClosed (patchFamily Y L) := isClosed_biUnion_finset fun s hs => patch_closed F hh cap (mem_filter.mp hs).1
  have Rc : IsClosed (patchFamily Y R) := isClosed_biUnion_finset fun s hs => patch_closed F hh cap (mem_filter.mp hs).1
  let D := normRay '' segment ℝ (Y i) (Y j)
  have pc : IsPreconnected D := (convex_segment (Y i) (Y j)).isPreconnected.image normRay
    (ray_continuous (fun _ h => long_ne_zero (ha.2 i) (ha.2 j) short h))
  have no (s : Finset Label) (t : s∈F.tiles) (h₁ : i∈s) : j∉s := fun hj =>
    Bool.noConfusion (miss.symm.trans ((F.edge ..).mpr ⟨ij,s,t,h₁,hj⟩))
  have inside (x : V) (hx : x∈D) : x∈patchFamily Y L ∪ patchFamily Y R := by
    obtain ⟨v,hv,rfl⟩ := hx
    obtain ⟨s,hs,p⟩ := sphere_covered F ha hh cap (unit_ray (long_ne_zero (ha.2 _) (ha.2 _) short hv))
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


open GeometrySupportAngle InnerProductGeometry
open scoped NNReal

theorem ray_sector {Y : Config} (F : Faceted Y) (ha : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀n : V, ‖n‖=1 → ∃i,h<⟪n,Y i⟫) {i j : Label} (ij : i≠j) (miss : adjacent F.mask i j=false)
    (short : |⟪Y i,Y j⟫|<1) :
    ∃ x y : Label, i≠x ∧ i≠y ∧ x≠y ∧ adjacent F.mask i x=true ∧ adjacent F.mask i y=true ∧
      (∃ n : V, ∃ d : ℝ, ‖n‖=1 ∧ h<d ∧ ⟪n,Y i⟫=d ∧ ⟪n,Y x⟫=d ∧ ⟪n,Y y⟫=d) ∧
      InnerProductGeometry.angle (tangent (Y i) (Y x)) (tangent (Y i) (Y y)) =
        InnerProductGeometry.angle (tangent (Y i) (Y x)) (tangent (Y i) (Y j)) +
        InnerProductGeometry.angle (tangent (Y i) (Y j)) (tangent (Y i) (Y y)) := by
  classical
  obtain ⟨s,hs,t,ht,si,ti,_,v,hv,z,hz,eq⟩ := long_patches F ha hh cap ij miss (abs_lt.mp short).1
  have subset : s∩t ⊆ s.erase i := by
    intro w hw
    have p := mem_inter.mp hw
    exact mem_erase.mpr ⟨fun e=>ti (e ▸ p.2),p.1⟩
  have hz' := cell_mono Y subset hz
  have zn := tile_nonzero F hh cap ht (cell_mono Y inter_subset_right hz)
  have vn := long_ne_zero (ha.2 i) (ha.2 j) (abs_lt.mp short).1 hv
  obtain ⟨a,b,_,bp,sum,ab⟩ := hv
  have bpos : 0<b := by
    refine bp.lt_of_ne fun e => ti ((patch_label F ha hh cap ht i).mp ?_)
    have vi : v=Y i := by rw [←ab,←e,zero_smul,add_zero,show a=1 by linarith only [sum,e],one_smul]
    exact ⟨z,cell_mono Y inter_subset_right hz,eq.trans (by simp [vi,normRay,ha.2])⟩
  obtain ⟨x,y,xy,pair⟩ := Finset.card_eq_two.mp
    (show (s.erase i).card=2 by rw [card_erase_of_mem si,F.tile_card hs])
  have xm := mem_erase.mp (show x∈s.erase i by simp [pair])
  have ym := mem_erase.mp (show y∈s.erase i by simp [pair])
  refine ⟨x,y,xm.1.symm,ym.1.symm,xy,(F.edge ..).mpr ⟨xm.1.symm,s,hs,si,xm.2⟩,
    (F.edge ..).mpr ⟨ym.1.symm,s,hs,si,ym.2⟩,?_,?_⟩
  · obtain ⟨n,d,hn,dh,on,_⟩ := F.tile_plane cap hs
    exact ⟨n,d,hn,dh,on i si,on x xm.2,on y ym.2⟩
  rw [pair] at hz'
  have pairseg : geomCell Y {x,y}=segment ℝ (Y x) (Y y) := by
    unfold geomCell
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_pair,convexHull_pair]
  rw [pairseg] at hz'
  obtain ⟨u,w,up,wp,_,p⟩ := hz'
  let k := ‖z‖/‖v‖
  have kp : 0<k := div_pos (norm_pos_iff.mpr zn) (norm_pos_iff.mpr vn)
  have form : u • Y x+w • Y y=k • (a • Y i + b • Y j) := by rw [p,ab];exact ray_eq zn eq
  have pr := congrArg (tangent (Y i)) form
  simp only [tangent,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha.2,one_pow,mul_one] at pr
  have mem : (k*b) • tangent (Y i) (Y j) ∈ Submodule.span ℝ≥0 {tangent (Y i) (Y x),tangent (Y i) (Y y)} := by
    rw [Submodule.mem_span_pair]
    refine ⟨⟨u,up⟩,⟨w,wp⟩,?_⟩
    change u • tangent (Y i) (Y x)+w • tangent (Y i) (Y y)=(k*b) • tangent (Y i) (Y j)
    unfold tangent
    linear_combination (norm:=module) pr
  have pos := mul_pos kp bpos
  have res := angle_eq_angle_add_add_angle_add_of_mem_span
    (smul_ne_zero pos.ne' (tangent_ne (ha.2 i) (ha.2 j) short)) mem
  rwa [angle_smul_right_of_pos _ _ pos,angle_smul_left_of_pos _ _ pos] at res

#print axioms ray_sector
end T20.CaseGeometry.ArcPath
