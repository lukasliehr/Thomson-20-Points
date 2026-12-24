import T20.Common.Threshold
import T20.HullOppositeThreshold
import T20.HullEdgesDisjoint
import T20.GeometryPoleStarResult
open scoped RealInnerProductSpace
namespace T20.Common
open InnerProductGeometry Real GeometrySupportAngle
open T20.CaseGeometry (Label Faceted adjacent sideMap)
noncomputable section

structure StrongPlane (w x y : V) : Prop where
  plane : ∃ (n : V) (s : ℝ), ‖n‖=1 ∧ 0.805 < s ∧ ⟪n,x⟫=s ∧ ⟪n,y⟫=s ∧ ⟪n,w⟫≤ s

theorem upper {w x y : V} (hw : ‖w‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (edge : StrongPlane w x y) (px : ⟪w,x⟫∈Set.Icc (0:ℝ) 0.778) (py : ⟪w,y⟫∈Set.Icc (0:ℝ) 0.778) :
    angle (tangent w x) (tangent w y) ≤ alpha ⟪w,x⟫+alpha ⟪w,y⟫ := by
  obtain ⟨n,s,hn,h,a,b,c⟩ := edge.plane
  have r := support_upper hw hx hn (by norm_num : (0.805:ℝ)∈Set.Ioo 0 1)
    ⟨px.1,by linarith only [px.2]⟩ h.le a c
  have t := support_upper hw hy hn (by norm_num : (0.805:ℝ)∈Set.Ioo 0 1)
    ⟨py.1,by linarith only [py.2]⟩ h.le b c
  rw [angle_comm] at t
  exact (angle_le_angle_add_angle _ (tangent w n) _).trans (add_le_add r t)

theorem nested {u v w z : V} (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1) (hz : ‖z‖=1)
    (pu : ⟪w,u⟫∈Set.Icc (0:ℝ) 0.778) (pv : ⟪w,v⟫∈Set.Icc (0:ℝ) 0.778)
    (uz : StrongPlane w u z) (vz : StrongPlane w v z)
    (posU : 0≤⟪u,z⟫) (posV : 0≤⟪v,z⟫) (cap : ⟪w,z⟫≤0.778)
    (mean : ⟪w,u⟫+⟪w,v⟫≤1.53) (star : ⟪w,u⟫+⟪w,v⟫+⟪w,z⟫≤2.247)
    {a b c k : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0<c) (hk : 0<k)
    (eq : a • u+b • v+c • z=k • w) : ⟪u,v⟫ < 0.365 := by
  have pz : ⟪w,z⟫∈Set.Icc (0:ℝ) 0.778 := by
    have e := congrArg (fun t:V => ⟪t,z⟫) eq
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hz,one_pow,mul_one] at e
    exact ⟨nonneg_of_mul_nonneg_right ((add_nonneg (add_nonneg (mul_nonneg ha posU)
      (mul_nonneg hb posV)) hc.le).trans_eq e) hk,cap⟩
  have proj : a • tangent w u+b • tangent w v+c • tangent w z=0 := by
    have e := congrArg (fun t:V=>⟪w,t⟫) eq
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hw,one_pow,mul_one] at e
    calc
      _ = (a • u+b • v+c • z)-(a*⟪w,u⟫+b*⟪w,v⟫+c*⟪w,z⟫) • w := by unfold tangent; module
      _ = _ := by rw [eq,e,sub_self]
  have nz {r : V} (hr : ‖r‖=1) (p : ⟪w,r⟫∈Set.Icc (0:ℝ) 0.778) : tangent w r ≠ 0 :=
    tangent_ne hw hr (by rw [abs_of_nonneg p.1];linarith only [p.2])
  have circ := surrounds ha hb hc (nz hz pz) proj
  have a1 := upper hw hu hz uz pu pz
  rw [angle_comm] at a1
  have a2 := upper hw hv hz vz pv pz
  have h := angle_threshold (θ:=angle (tangent w u) (tangent w v)) pu pv pz (angle_le_pi _ _)
    (by linarith only [circ,a1,a2]) mean star
  have identity := cos_angle (tangent w u) (tangent w v)
  rw [tangent_inner hw,tangent_norm hw hu,tangent_norm hw hv] at identity
  have pos := mul_pos (norm_pos_iff.mpr (nz hu pu)) (norm_pos_iff.mpr (nz hv pv))
  rw [tangent_norm hw hu,tangent_norm hw hv] at pos
  rw [identity,mul_div_cancel₀ _ pos.ne'] at h
  linarith only [h]
#print axioms nested
end
end T20.Common
