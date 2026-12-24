import T20.Contact.Cone
namespace T20.Counts
open T20.Inner CaseGeometry GeometryDiagonal
open scoped RealInnerProductSpace
noncomputable section

theorem two_sides {Y : Config} (ha : admissible Y) (hs : stationary Y) (hu : energy Y≤150.881568334)
    (sep : Crossing.Separated Y) (bound : Crossing.ExcludeMarked)
    {i j k l : I} (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l)
    (t : 0.425≤⟪Y i,Y j⟫) (x : 0.425≤⟪Y i,Y k⟫) (y : 0.425≤⟪Y j,Y k⟫)
    (x' : 0.425≤⟪Y i,Y l⟫) (y' : 0.425≤⟪Y j,Y l⟫)
    (same : decide (0<sideMap (Y i) (Y j) (Y k)) = decide (0<sideMap (Y i) (Y j) (Y l))) : False := by
  let u := Y i;let v := Y j;let w := Y k;let z := Y l
  have kw : sideMap u v w ≠ 0 := triangle_ne (ha.2 _) (ha.2 _) (ha.2 _)
    ⟨t,sep i j ij⟩ ⟨x,sep i k ik⟩ ⟨y,sep j k jk⟩
  have lz : sideMap u v z ≠ 0 := triangle_ne (ha.2 _) (ha.2 _) (ha.2 _)
    ⟨t,sep i j ij⟩ ⟨x',sep i l il⟩ ⟨y',sep j l jl⟩
  let a := sideMap z v w/sideMap u v w
  let b := sideMap u z w/sideMap u v w
  let c := sideMap u v z/sideMap u v w
  have cp : 0<c := by
    have iff : 0<sideMap u v w ↔ 0<sideMap u v z := by
      simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp same
    rcases kw.lt_or_gt with n|p
    · exact div_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt (mt iff.mpr (not_lt_of_ge n.le))) lz) n
    · exact div_pos (iff.mp p) p
  have eq : z=a • u+b • v+c • w := basis_expand u v w z kw
  rcases le_total 0 a with ap|an <;> rcases le_total 0 b with bp|bn
  · exact empty_cone (ha.2 i) (ha.2 j) (ha.2 k) (ha.2 l) t x y (sep i l il) (sep j l jl) (sep k l kl)
      ap bp cp (by norm_num : (0:ℝ)≤1) (by rw [one_smul];exact eq.symm)
  · have r : a • u+c • w=(-b) • v+(1:ℝ) • z := by rw [eq];module
    apply Crossing.no_meet bound ha hs sep hu ik jl ij il jk.symm kl x y' (weighted_arc ap cp)
    rw [r]; exact weighted_arc (neg_nonneg.mpr bn) one_pos
  · have r : b • v+c • w=(-a) • u+(1:ℝ) • z := by rw [eq];module
    apply Crossing.no_meet bound ha hs sep hu jk il ij.symm jl ik.symm kl y x' (weighted_arc bp cp)
    rw [r]; exact weighted_arc (neg_nonneg.mpr an) one_pos
  · apply empty_cone (ha.2 i) (ha.2 j) (ha.2 l) (ha.2 k) t x' y' (sep i k ik) (sep j k jk) (sep l k kl.symm)
      (neg_nonneg.mpr an) (neg_nonneg.mpr bn) one_pos cp.le
    change (-a) • u+(-b) • v+(1:ℝ) • z=c • w
    rw [eq];module

theorem common_limit {Y : Config} (ha : admissible Y) (hs : stationary Y) (hu : energy Y≤150.881568334)
    (sep : Crossing.Separated Y) (bound : Crossing.ExcludeMarked) : CommonLimit Y := by
  intro i j h
  have side {i j} (h : j ∈ neighbors Y i) : i ≠ j ∧ 0.425≤⟪Y i,Y j⟫ :=
    (flag_iff Y i j).mp (decide_eq_true h)
  let s := neighbors Y i ∩ neighbors Y j
  let sign := fun k : ↥s => decide (0<sideMap (Y i) (Y j) (Y k))
  have inj : Function.Injective sign := by
    intro k l same
    obtain ⟨p,q⟩ := Finset.mem_inter.mp k.property
    obtain ⟨r,t⟩ := Finset.mem_inter.mp l.property
    apply Subtype.ext
    by_contra ne
    exact two_sides ha hs hu sep bound (side h).1 (side p).1 (side r).1 (side q).1 (side t).1 ne
      (side h).2 (side p).2 (side q).2 (side r).2 (side t).2 same
  have r := Fintype.card_le_of_injective sign inj
  rw [Fintype.card_coe] at r
  exact r
#print axioms common_limit
end
end T20.Counts
