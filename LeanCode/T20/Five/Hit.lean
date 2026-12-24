import T20.GeometryMissingEdge
open Set Metric Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T20.CaseGeometry.ArcPath

private theorem between {x y z : V} {a b k : ℝ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (p : 0.355≤⟪x,y⟫) (xz : ⟪x,z⟫≤0.778) (yz : ⟪y,z⟫≤0.778)
    (ap : 0≤a) (bp : 0≤b) (ab : a+b=1) (kp : 0<k) (e : a • x+b • y=k • z) : False := by
  have h := congrArg (fun v:V=>⟪v,z⟫) e
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hz,one_pow,mul_one] at h
  have hi : k≤0.778 := by
    linarith only [h,mul_le_mul_of_nonneg_left xz ap,mul_le_mul_of_nonneg_left yz bp,ab]
  have eq := congrArg (fun v:V=>⟪v,v⟫) e
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm x y] at eq
  simp only [real_inner_self_eq_norm_sq,hx,hy,hz,one_pow,mul_one] at eq
  nlinarith only [eq,mul_le_mul_of_nonneg_left p (mul_nonneg ap bp),sq_nonneg (a-b),
    congrArg (·^2) ab,mul_self_le_mul_self kp.le hi]

private theorem cell_pair_at (Y : Config) (x y : Label) : geomCell Y {x,y}=segment ℝ (Y x) (Y y) := by
  unfold geomCell
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_pair,convexHull_pair]

theorem first_hit {Y : Config} (F : Faceted Y) (ha : admissible Y)
    (pairCap : ∀i j,i≠j → ⟪Y i,Y j⟫≤0.778)
    {h : ℝ} (hh : 0≤h) (cap : ∀n : V, ‖n‖=1 → ∃i,h<⟪n,Y i⟫)
    {i j : Label} (ij : i≠j) (miss : adjacent F.mask i j=false) (short : 0.355≤⟪Y i,Y j⟫) :
    ∃ P : Hit Y F i j, triangle F.mask P.left P.right i := by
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
    intro zl
    apply between (ha.2 i) (ha.2 j) (ha.2 l) short (pairCap _ _ il) (pairCap _ _ jl) ap bp sum (inv_pos.mpr kp)
    rw [ab,←zl,ze,smul_smul,inv_mul_cancel₀ kp.ne',one_smul]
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
  have edgez : z ∈ segment ℝ (Y x) (Y y) := by rwa [exy,cell_pair_at] at hz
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
    lt_of_le_of_ne dp (Ne.symm nz_d),sum,cd,kt,cz.trans (ze.trans (congrArg (k • ·) ab.symm))⟩,
    ⟨xy,fun p=> isE (p ▸ yE),fun p=>isE (p ▸ xE),adj,
      (F.edge ..).mpr ⟨fun p=>isE (p ▸ yE),s,hs,es yE,si⟩,
      (F.edge ..).mpr ⟨fun p=>isE (p ▸ xE),s,hs,si,es xE⟩⟩⟩
#print axioms first_hit
end T20.CaseGeometry.ArcPath
