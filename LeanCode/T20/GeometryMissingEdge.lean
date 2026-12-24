import T20.GeometryArcCrossing
import T20.GeometryWeightedCrossing
import T20.GeometryCap798Result

open Set Metric Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.CaseGeometry.ArcPath

structure Hit (Y : Config) (F : Faceted Y) (i j : Label) where
  left : Label
  right : Label
  adjacent_edge : adjacent F.mask left right=true
  ik : i≠left
  il : i≠right
  jk : j≠left
  jl : j≠right
  distinct : left≠right
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  k : ℝ
  apos : 0<a
  bpos : 0<b
  cpos : 0<c
  dpos : 0<d
  left_sum : a+b=1
  right_sum : c+d=1
  dilates : 1≤k
  cross : c • Y left+d • Y right=k • (a • Y i+b • Y j)

private theorem cell_pair (Y : Config) (x y : Label) : geomCell Y {x,y}=segment ℝ (Y x) (Y y) := by
  unfold geomCell
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_pair,convexHull_pair]

theorem hit_of_missing {Y : Config} (F : Faceted Y) (ha : admissible Y)
    (pairCap : ∀i j,i≠j → ⟪Y i,Y j⟫≤0.778)
    {h : ℝ} (hh : 0≤h) (cap : ∀n : V, ‖n‖=1 → ∃i,h<⟪n,Y i⟫)
    {i j : Label} (ij : i≠j) (miss : adjacent F.mask i j=false) (short : 0.425≤⟪Y i,Y j⟫) :
    Nonempty (Hit Y F i j) := by
  classical
  have pos : 0<⟪Y i,Y j⟫ := by linarith only [short]
  obtain ⟨s,hs,t,ht,si,ti,sj,v,hv,z,hz,eq⟩ := crossing_patches F ha hh cap ij miss pos
  let e := s∩t
  change z∈geomCell Y e at hz
  have es : e ⊆ s := inter_subset_left
  have et : e ⊆ t := inter_subset_right
  have zs := cell_mono Y es hz
  have zt := cell_mono Y et hz
  have zn := tile_nonzero F hh cap hs zs
  have vn := chord_ne_zero (ha.2 i) (ha.2 j) pos hv
  have isE : i∉e := fun x=>ti (et x)
  have jsE : j∉e := fun x=>sj (es x)
  obtain ⟨a,b,ap,bp,sum,ab⟩ := hv
  let k := ‖z‖/‖v‖
  have kp : 0<k := div_pos (norm_pos_iff.mpr zn) (norm_pos_iff.mpr vn)
  have ze : z=k • v := ray_eq zn eq
  have no_vertex (l : Label) (he : l∈e) : z ≠ Y l := by
    have il : i≠l := fun p=>isE (p ▸ he)
    have jl : j≠l := fun p=>jsE (p ▸ he)
    have crit := GeometryShortTriangle.empty (ha.2 i) (ha.2 j) (ha.2 j) (ha.2 l) short short
      (show 0.425≤⟪Y j,Y j⟫ by rw [real_inner_self_eq_norm_sq,ha.2]; norm_num)
      (pairCap _ _ il) (pairCap _ _ jl) (pairCap _ _ jl) ap bp (by simp : (0:ℝ)≤0)
      (by linarith only [sum]) (inv_nonneg.mpr kp.le)
    intro zl
    apply crit
    rw [zero_smul,add_zero,ab,←zl,ze,smul_smul,inv_mul_cancel₀ kp.ne',one_smul]
  have esize : e.card=2 := by
    have strict : e ⊂ s := lt_of_le_of_ne es (fun eq => isE (eq ▸ si))
    have r := Finset.card_lt_card strict
    rw [F.tile_card hs] at r
    by_contra! bad
    have low : e.card=0 ∨ e.card=1 := by omega
    rcases low with q|q
    · have emp := Finset.card_eq_zero.mp q
      simpa [emp,geomCell] using hz
    · obtain ⟨l,l0⟩ := Finset.card_eq_one.mp q
      have zl : z=Y l := by simpa [l0,geomCell] using hz
      exact no_vertex l (by simp [l0]) zl
  obtain ⟨x,y,xy,exy⟩ := Finset.card_eq_two.mp esize
  have xE : x∈e := by simp [exy]
  have yE : y∈e := by simp [exy]
  have adj := (F.edge x y).mpr ⟨xy,s,hs,es xE,es yE⟩
  have edgez : z ∈ segment ℝ (Y x) (Y y) := by rwa [exy,cell_pair] at hz
  obtain ⟨c,d,cp,dp,cd,cz⟩ := edgez
  have nz_a : a≠0 := by
    intro a0
    have b1 : b=1 := by linarith
    have vj : v=Y j := by simpa [a0,b1] using ab.symm
    have m : Y j∈patch Y s := ⟨z,zs,by simpa [vj,normRay,ha.2] using eq⟩
    exact sj ((patch_label F ha hh cap hs j).mp m)
  have nz_b : b≠0 := by
    intro b0
    have a1 : a=1 := by linarith
    have vi : v=Y i := by simpa [b0,a1] using ab.symm
    have m : Y i∈patch Y t := ⟨z,zt,by simpa [vi,normRay,ha.2] using eq⟩
    exact ti ((patch_label F ha hh cap ht i).mp m)
  have nz_c : c≠0 := by
    intro c0
    have d1 : d=1 := by linarith
    exact no_vertex y yE (by simpa [c0,d1] using cz.symm)
  have nz_d : d≠0 := by
    intro d0
    have c1 : c=1 := by linarith
    exact no_vertex x xE (by simpa [d0,c1] using cz.symm)
  obtain ⟨n,H,hn,hH,side,upper⟩ := F.tile_plane cap hs
  have zside : ⟪n,z⟫=H := tile_level s side zs
  have vbound : ⟪n,v⟫≤H := by
    rw [←ab,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left (upper i) ap,mul_le_mul_of_nonneg_left (upper j) bp,congrArg (·*H) sum]
  have kt : 1≤k := by
    rw [ze,real_inner_smul_right] at zside
    by_contra! h
    nlinarith only [mul_le_mul_of_nonneg_left vbound kp.le,zside,mul_pos (sub_pos.mpr h) (hh.trans_lt hH)]
  exact ⟨⟨x,y,adj,fun e=>isE (e ▸ xE),fun e=>isE (e ▸ yE),fun e=>jsE (e ▸ xE),fun e=>jsE (e ▸ yE),xy,
    a,b,c,d,k,lt_of_le_of_ne ap (Ne.symm nz_a),lt_of_le_of_ne bp (Ne.symm nz_b),lt_of_le_of_ne cp (Ne.symm nz_c),
    lt_of_le_of_ne dp (Ne.symm nz_d),sum,cd,kt,cz.trans (ze.trans (congrArg (k • ·) ab.symm))⟩⟩
end T20.CaseGeometry.ArcPath
