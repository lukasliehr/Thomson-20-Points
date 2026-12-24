import T20.Common.Nested
import T20.Common.WideDet
namespace T20.Common
open CaseGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
variable {Y : Config} (F : Faceted Y) (hy : admissible Y) (hs : stationary Y)
    (hu : lowEnergy Y) (cap : ∀ n : V, ‖n‖=1 → ∃ i,0.805 < ⟪n,Y i⟫)
include hy hs hu cap

omit hs hu in
theorem edge_info {i j : Label} (e : adjacent F.mask i j=true) :
    0.296≤⟪Y i,Y j⟫ ∧ ∀ k,StrongPlane (Y k) (Y i) (Y j) := by
  obtain ⟨_,s,t,a,b⟩ := (F.edge ..).mp e
  obtain ⟨n,d,hn,hd,on,top⟩ := F.tile_plane cap t
  have w := edge_product_of_support hn (hy.2 i) (hy.2 j) (by norm_num : (0:ℝ)≤0.805)
    (hd.trans_eq (on i a).symm) (hd.trans_eq (on j b).symm)
  exact ⟨by linarith only [w],fun k=>⟨n,d,hn,hd,on i a,on j b,top k⟩⟩

theorem no_nested {i j w z : Label} (ij : i≠j) (wz : w≠z)
    (iw : adjacent F.mask i w=true) (jw : adjacent F.mask j w=true)
    (iz : adjacent F.mask i z=true) (jz : adjacent F.mask j z=true)
    (high : 0.365≤product Y i j) {a b c k : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hc : 0<c) (hk : 0<k)
    (eq : a • Y i + b • Y j + c • Y z=k • Y w) : False := by
  have wi := ((F.edge ..).mp iw).1.symm
  have wj := ((F.edge ..).mp jw).1.symm
  have zi := ((F.edge ..).mp iz).1
  have zj := ((F.edge ..).mp jz).1
  have sep := Separation.cap0778 hy hs hu
  have lo {i : Label} (e : adjacent F.mask i w=true) : 0≤⟪Y w,Y i⟫ := by
    rw [real_inner_comm (Y i) (Y w)]
    linarith only [(edge_info F hy cap e).1]
  have two : (⟪Y w,Y i⟫+⟪Y w,Y j⟫)/2 < 0.765 :=
    Valence.twoSpokes_le_of_valid Valence.twoValid hy hs hu wi wj ij
  have three : (⟪Y w,Y i⟫+⟪Y w,Y j⟫+⟪Y w,Y z⟫)/3 < 0.749 :=
    Valence.threeSpokes_le_of_valid Valence.starValid hy hs hu wi wj wz ij zi zj
  have x := edge_info F hy cap iz
  have y := edge_info F hy cap jz
  exact (not_lt_of_ge high) (nested (hy.2 i) (hy.2 j) (hy.2 w) (hy.2 z)
    ⟨lo iw,(sep _ _ wi).le⟩ ⟨lo jw,(sep _ _ wj).le⟩ (x.2 _) (y.2 _)
    (by linarith only [x.1]) (by linarith only [y.1]) (sep _ _ wz).le
    (by linarith only [two]) (by linarith only [three]) ha hb hc hk eq)

theorem distinct_sides {i j k l : Label} (ij : i≠j) (kl : k≠l)
    (x : Pair.Shared F.mask i j k) (y : Pair.Shared F.mask i j l)
    (high : 0.365≤product Y i j)
    (same : decide (0<sideMap (Y i) (Y j) (Y k))=decide (0<sideMap (Y i) (Y j) (Y l))) : False := by
  let u := Y i;let v := Y j;let w := Y k;let z := Y l
  have sep := Separation.cap0778 hy hs hu
  have sepE {p q} (e : adjacent F.mask p q=true) : ⟪Y p,Y q⟫ ∈ Set.Icc (0.296:ℝ) 0.778 :=
    ⟨(edge_info F hy cap e).1,(sep p q ((F.edge ..).mp e).1).le⟩
  have base : ⟪u,v⟫∈Set.Icc (0.296:ℝ) 0.778 :=
    ⟨(by norm_num : (0.296:ℝ)≤0.365).trans high,(sep _ _ ij).le⟩
  have kw : sideMap u v w≠0 := triangle_ne (hy.2 _) (hy.2 _) (hy.2 _) base (sepE x.1) (sepE x.2)
  have lz : sideMap u v z≠0 := triangle_ne (hy.2 _) (hy.2 _) (hy.2 _) base (sepE y.1) (sepE y.2)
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
  have forward (ap : 0≤a) (bp : 0≤b) : False :=
    no_nested F hy hs hu cap ij kl.symm y.1 y.2 x.1 x.2 high ap bp cp (by norm_num : (0:ℝ)<1)
      (by rw [one_smul];exact eq.symm)
  have back (an : a≤0) (bn : b≤0) : False :=
    no_nested F hy hs hu cap ij kl x.1 x.2 y.1 y.2 high (neg_nonneg.mpr an) (neg_nonneg.mpr bn) one_pos cp
      (by change (-a) • u + (-b) • v + (1:ℝ) • z = c • w;rw [eq];module)
  have hh : (0:ℝ)≤0.805 := by norm_num
  rcases lt_or_ge a 0 with an|ap
  · rcases lt_or_ge 0 b with bp|bn
    · apply F.no_crossing_edges hy hh cap (i:=j) (j:=k) (k:=i) (l:=l) x.2 y.1 ij.symm
        ((F.edge ..).mp y.2).1 ((F.edge ..).mp x.1).1.symm kl bp cp (neg_pos.mpr an) one_pos
      change b • v + c • w = (-a) • u + (1:ℝ) • z
      rw [eq];module
    · exact back an.le bn
  · rcases lt_or_ge b 0 with bn|bp
    · rcases lt_or_eq_of_le ap with pos|e
      · apply F.no_crossing_edges hy hh cap (i:=i) (j:=k) (k:=j) (l:=l) x.1 y.2 ij
          ((F.edge ..).mp y.1).1 ((F.edge ..).mp x.2).1.symm kl pos cp (neg_pos.mpr bn) one_pos
        change a • u + c • w = (-b) • v + (1:ℝ) • z
        rw [eq];module
      · exact back e.ge bn.le
    · exact forward ap bp

theorem three_common (i j : Label) (ij : i≠j)
    (three : 3≤(Pair.Geometry.sharedVertices F.mask i j).card) : product Y i j≤73/200 := by
  by_contra! bad
  let s := Pair.Geometry.sharedVertices F.mask i j
  let sign := fun k : ↥s => decide (0<sideMap (Y i) (Y j) (Y k))
  have inj : Function.Injective sign := by
    intro k l same
    apply Subtype.ext
    by_contra ne
    exact distinct_sides F hy hs hu cap ij ne (mem_filter.mp k.property).2 (mem_filter.mp l.property).2
      (by linarith only [bad]) same
  have r := Fintype.card_le_of_injective sign inj
  rw [Fintype.card_coe] at r
  exact (by decide : ¬3≤Fintype.card Bool) (three.trans r)
#print axioms three_common
end
end T20.Common
