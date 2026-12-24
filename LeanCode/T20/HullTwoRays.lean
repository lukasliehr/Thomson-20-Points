import T20.HullRayAngles
import T20.GeometryPoleTwoBound
import T20.HullRealization
namespace T20.GeometryDistance
open Real GeometrySupportAngle InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section

theorem two_rays {U A B V' N : V}
    (hu : ‖U‖=1) (ha : ‖A‖=1) (hb : ‖B‖=1) (hv : ‖V'‖=1) (hn : ‖N‖=1)
    {s : ℝ} (sh : 0.805<s) (sn : ⟪N,U⟫=s) (sa : ⟪N,A⟫=s) (sb : ⟪N,B⟫=s)
    {T m : ℚ} (step : Step T m) (lo : (T:ℝ)≤⟪U,V'⟫) (hi : ⟪U,V'⟫≤(m:ℝ))
    (ta : ⟪A,V'⟫≤(m:ℝ)) (tb : ⟪B,V'⟫≤(m:ℝ))
    (pos : 0≤⟪U,B⟫) (ord : ⟪U,B⟫≤⟪U,A⟫) (cap : ⟪U,A⟫≤0.778)
    (mean : (⟪U,A⟫+⟪U,B⟫)/2≤0.765)
    (eq : angle (tangent U A) (tangent U B)=angle (tangent U A) (tangent U V')+
      angle (tangent U V') (tangent U B)) : False := by
  obtain ⟨j,hx,hy⟩ := bins ord cap mean
  obtain ⟨x,y,z⟩ := bounds j
  have h : cell T m j ∧ extra T m j := by
    rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨step1 j,extra1 j⟩
    · exact ⟨step2 j,extra2 j⟩
  have cost : arccos (c (high j))+arccos (c (low j)) <
      arccos (a T m (high j))+arccos (a T m (low j)) := angle_comparison h.1 h.2
  have u := single hu ha hv hn sh sn sa step (x.trans y) z h.2.1 lo hi ta (pos.trans ord) hx
  have v := single hu hb hv hn sh sn sb step x (y.trans_lt z) h.2.2.1 lo hi tb pos hy
  have tri := angle_le_angle_add_angle (tangent U A) (tangent U N) (tangent U B)
  rw [angle_comm (tangent U N) (tangent U B),eq,angle_comm (tangent U V') (tangent U B)] at tri
  exact cost.not_ge ((add_le_add u.2 v.2).trans (tri.trans (add_le_add u.1 v.1)))

open CaseGeometry
theorem farther {Y : Config} (F : Faceted Y) (ha : admissible Y) (hs : stationary Y) (he : energy Y≤150.881568334)
    (two : Valence.twoMark.Valid Valence.two)
    (cover : ∀n : V, ‖n‖=1 → ∃i,0.805<⟪n,Y i⟫)
    {i j : Label} (ij : i≠j) (miss : ¬ Pair.PackedEdge F.mask i j)
    {T m : ℚ} (step : Step T m) (hi : product Y i j≤(m:ℝ))
    (reach : ∀ k, Pair.PackedEdge F.mask i k → product Y k j≤(m:ℝ)) :
    product Y i j < (T:ℝ) := by
  by_contra! lo
  have short : |⟪Y i,Y j⟫|<1 := by
    unfold product at lo hi
    rw [abs_lt]
    rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at lo hi <;> constructor <;> linarith only [lo,hi]
  obtain ⟨x,y,ix,iy,xy,ex,ey,⟨n,d,hn,hd,ni,nx,ny⟩,eq⟩ :=
    ArcPath.ray_sector F ha (by norm_num : (0:ℝ)≤0.805) cover ij (Bool.eq_false_iff.mpr miss) short
  have pos {w : Label} (nw : ⟪n,Y w⟫=d) : 0≤⟪Y i,Y w⟫ := by
    have e := edge_product_of_support hn (ha.2 i) (ha.2 w) (by norm_num : (0:ℝ)≤0.805)
      (hd.trans_eq ni.symm) (hd.trans_eq nw.symm)
    linarith only [e]
  have pair := Separation.cap0778 ha hs he
  rcases le_total ⟪Y i,Y y⟫ ⟪Y i,Y x⟫ with ord|ord
  · exact two_rays (ha.2 i) (ha.2 x) (ha.2 y) (ha.2 j) hn hd ni nx ny step lo hi
      (reach x ex) (reach y ey) (pos ny) ord (pair _ _ ix).le
      (Valence.twoSpokes_le_of_valid two ha hs he ix iy xy).le eq
  · rw [angle_comm (tangent (Y i) (Y x)) (tangent (Y i) (Y y)),
      angle_comm (tangent (Y i) (Y x)) (tangent (Y i) (Y j)),
      angle_comm (tangent (Y i) (Y j)) (tangent (Y i) (Y y)),add_comm] at eq
    exact two_rays (ha.2 i) (ha.2 y) (ha.2 x) (ha.2 j) hn hd ni ny nx step lo hi
      (reach y ey) (reach x ex) (pos nx) ord (pair _ _ iy).le
      (Valence.twoSpokes_le_of_valid two ha hs he iy ix xy.symm).le eq

#print axioms farther
end
end T20.GeometryDistance
