import T20.HullShortestSector
import T20.GeometryShortTriangle
import T20.SepCap
open Set Metric Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.CaseGeometry.ArcPath

def normRay (v : V) := ‖v‖⁻¹ • v
def patch (Y : Config) (s : Finset Label) := normRay '' geomCell Y s

theorem ray_continuous {S : Set V} (h : ∀ x∈S,x≠0) : ContinuousOn normRay S :=
  ((continuous_norm.continuousOn.inv₀ (fun x hx => norm_ne_zero_iff.mpr (h x hx))).smul continuousOn_id)

theorem unit_ray {x : V} (h : x≠0) : ‖normRay x‖=1 := by
  rw [normRay,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem ray_eq {u v : V} (hu : u≠0) (he : normRay u=normRay v) :
    u=(‖u‖/‖v‖) • v := by
  calc
    u = ‖u‖ • normRay u := by rw [normRay,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu),one_smul]
    _ = _ := by rw [he,normRay,smul_smul,div_eq_mul_inv]

theorem tile_level {Y : Config} (s : Finset Label) {n : V} {d : ℝ} (h : ∀i∈s,⟪n,Y i⟫=d) :
    geomCell Y s ⊆ {x | ⟪n,x⟫=d} :=
  convexHull_min (by rintro _ ⟨i,hi,rfl⟩; exact h i hi) (convex_hyperplane (innerSL ℝ n).isLinear d)

theorem tile_nonzero {Y : Config} (F : Faceted Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀n : V, ‖n‖=1 → ∃i,h<⟪n,Y i⟫) {s} (hs : s∈F.tiles) {x} (hx : x∈geomCell Y s) : x≠0 := by
  obtain ⟨n,d,_,hd,side,_⟩ := F.tile_plane cap hs
  have eq := tile_level s side hx
  rintro rfl
  exact (hh.trans_lt hd).ne (by simpa only [Set.mem_setOf_eq,inner_zero_right] using eq)

theorem patch_closed {Y : Config} (F : Faceted Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀n : V, ‖n‖=1 → ∃i,h<⟪n,Y i⟫) {s} (hs : s∈F.tiles) : IsClosed (patch Y s) :=
  ((s.finite_toSet.image Y).isCompact_convexHull ℝ |>.image_of_continuousOn
    (ray_continuous (fun _ hx => tile_nonzero F hh cap hs hx))).isClosed

theorem exposed_cell {Y : Config} (ha : admissible Y) {i : Label} {s : Finset Label}
    (x : Y i∈geomCell Y s) : i∈s := by
  by_contra missing
  have cut : geomCell Y s ⊆ {x | ⟪Y i,x⟫<1} := convexHull_min (by
    rintro _ ⟨j,hj,rfl⟩
    exact exposed_by_label ha (fun eq => missing (eq ▸ hj))) (convex_halfSpace_lt ((innerSL ℝ (Y i)).isLinear) 1)
  have bad : ⟪Y i,Y i⟫<1 := cut x
  simpa [real_inner_self_eq_norm_sq,ha.2] using bad

theorem patch_label {Y : Config} (F : Faceted Y) (ha : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀n : V, ‖n‖=1 → ∃i,h<⟪n,Y i⟫) {s} (hs : s∈F.tiles) (i : Label) :
    Y i∈patch Y s ↔ i∈s := by
  obtain ⟨t,ht,hi⟩ := F.vertex_tile ha hh cap i
  have inside : Y i∈geomCell Y t := subset_convexHull ℝ _ ⟨i,hi,rfl⟩
  constructor
  · rintro ⟨v,hv,e⟩
    have nb := F.tile_boundary ha hh cap hs hv
    have nv := F.tile_boundary ha hh cap ht inside
    obtain ⟨g,_,rule⟩ := radial_boundary ha hh cap
    have eq : g v = g (Y i) := by rw [rule _ nb,rule _ nv,ha.2,inv_one,one_smul]; exact e
    exact exposed_cell ha ((g.injective eq) ▸ hv)
  · intro hi
    exact ⟨Y i,subset_convexHull ℝ _ ⟨i,hi,rfl⟩,by simp [normRay,ha.2]⟩

theorem sphere_covered {Y : Config} (F : Faceted Y) (ha : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀n : V, ‖n‖=1 → ∃i,h<⟪n,Y i⟫) {x : V} (hn : ‖x‖=1) :
    ∃ s∈F.tiles,x∈patch Y s := by
  obtain ⟨g,image,rule⟩ := radial_boundary ha hh cap
  have hx : x∈sphere (0:V) 1 := by simpa [mem_sphere] using hn
  obtain ⟨z,hz,ze⟩ := image ▸ hx
  have htiles := (F.boundary_tiles ha hh cap).le hz
  simp only [mem_iUnion,exists_prop] at htiles
  obtain ⟨s,hs,h⟩ := htiles
  exact ⟨s,hs,z,h,(rule z hz).symm.trans ze⟩

theorem patch_join {Y : Config} (F : Faceted Y) (ha : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀n : V, ‖n‖=1 → ∃i,h<⟪n,Y i⟫) {s t} (hs : s∈F.tiles) (ht : t∈F.tiles)
    {v : V} (vs : v∈patch Y s) (vt : v∈patch Y t) : ∃ z∈geomCell Y (s∩t), normRay z=v := by
  obtain ⟨x,hx,ex⟩ := vs
  obtain ⟨y,hy,ey⟩ := vt
  obtain ⟨g,_,rule⟩ := radial_boundary ha hh cap
  have gx := rule _ (F.tile_boundary ha hh cap hs hx)
  have gy := rule _ (F.tile_boundary ha hh cap ht hy)
  have eq : x=y := g.injective (gx.trans ((ex.trans ey.symm).trans gy.symm))
  rw [←eq] at hy
  exact ⟨x, (F.tile_intersection ha hh cap hs ht) ▸ (show x∈geomCell Y s∩geomCell Y t from ⟨hx,hy⟩),ex⟩
end T20.CaseGeometry.ArcPath
