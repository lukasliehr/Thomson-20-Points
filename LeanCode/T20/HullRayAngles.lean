import T20.HullRayRatios
namespace T20.GeometryDistance
open Real GeometrySupportAngle InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section
def high (j : Fin 130) : ℚ := 0.765+(0.778-0.765)*(j.val+1)/130
def low (j : Fin 130) : ℚ := 0.765-(0.778-0.765)*j.val/130

theorem bins {u v : ℝ} (vu : v≤u) (ub : u≤0.778) (mean : (u+v)/2 ≤ 0.765) :
    ∃ j : Fin 130,u≤(high j:ℝ) ∧ v≤(low j:ℝ) := by
  classical
  have ex : ∃ i : ℕ, u ≤ 0.765+((i:ℝ)+1)/10000 := ⟨129,by norm_num; linarith only [ub]⟩
  have sm : Nat.find ex ≤ 129 := Nat.find_min' ex (by norm_num; linarith only [ub])
  refine ⟨⟨Nat.find ex,by omega⟩,?_,?_⟩
  · have h := Nat.find_spec ex
    norm_num [high]; linarith only [h]
  · have convert (l : Fin 130) : (low l:ℝ)=0.765-(l.val:ℝ)/10000 := by norm_num [low]; ring
    rw [convert]
    change v ≤ 0.765-(Nat.find ex:ℝ)/10000
    by_cases z : Nat.find ex=0
    · rw [z,Nat.cast_zero]; linarith only [vu,mean]
    · have h := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
      rw [Nat.cast_sub (by omega : 1≤Nat.find ex),Nat.cast_one] at h
      linarith only [h,mean]

theorem bounds (j : Fin 130) :
    0.752≤low j ∧ low j≤high j ∧ high j<1 := by
  have h : (j.val:ℚ)<130 := by exact_mod_cast j.isLt
  unfold high low
  have hp := Nat.cast_nonneg (α:=ℚ) j.val
  constructor
  · linarith
  constructor <;> linarith

def Step (T m : ℚ) := (T= -0.428 ∧ m= -0.04) ∨ (T= -0.805 ∧ m= -0.428)

theorem single {U A V' N : V} (hu : ‖U‖=1) (ha : ‖A‖=1) (hv : ‖V'‖=1) (hn : ‖N‖=1)
    {s : ℝ} (sh : 0.805<s) (sn : ⟪N,U⟫=s) (sa : ⟪N,A⟫=s)
    {T m z : ℚ} (step : Step T m) (zg : 0.752≤z) (zl : z<1)
    (ap : 0<a T m z) (lo : (T:ℝ)≤⟪U,V'⟫) (hi : ⟪U,V'⟫≤(m:ℝ)) (target : ⟪A,V'⟫≤(m:ℝ))
    (up : 0≤⟪U,A⟫) (uz : ⟪U,A⟫≤(z:ℝ)) :
    angle (tangent U A) (tangent U N) ≤ arccos (c z) ∧
    arccos (a T m z) ≤ angle (tangent U A) (tangent U V') := by
  have sl : s<1 := by
    by_contra! ge
    have e : N=U := sub_eq_zero.mp (norm_eq_zero.mp
      (by nlinarith only [norm_sub_sq_real N U,hu,hn,sn,ge,norm_nonneg (N-U)]))
    rw [e] at sa
    exact (uz.trans_lt (by exact_mod_cast zl : (z:ℝ)<1)).not_ge (by rw [sa];exact ge)
  have p : -1<T ∧ T<m ∧ m<0 ∧ 0<m-T*z := by
    rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> refine ⟨by norm_num,by norm_num,by norm_num,?_⟩ <;> linarith only [zg]
  constructor
  · have w := support_cos zg zl sh.le sl up uz
    rw [←show ⟪U,N⟫=s from (real_inner_comm ..).trans sn] at w
    have r : (c z:ℝ) ≤ cos (angle (tangent U A) (tangent U N)) := by
      rw [cos_angle,tangent_inner hu,tangent_norm hu ha,tangent_norm hu hn,real_inner_comm N A,sa,
        ←show ⟪U,N⟫=s from (real_inner_comm ..).trans sn]
      exact w
    simpa only [arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] using arccos_le_arccos r
  · have w := target_cos p.1 p.2.1 p.2.2.1 (by linarith only [zg] : 0≤z) zl p.2.2.2 ap lo hi up uz target
    have r : cos (angle (tangent U A) (tangent U V')) ≤ (a T m z:ℝ) := by
      rw [cos_angle,tangent_inner hu,tangent_norm hu ha,tangent_norm hu hv,mul_comm ⟪U,A⟫]
      exact w
    simpa only [arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] using arccos_le_arccos r

#print axioms single
end
end T20.GeometryDistance
