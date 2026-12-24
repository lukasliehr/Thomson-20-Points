import T20.GeometryStrongInputs

open scoped RealInnerProductSpace
noncomputable section
namespace T20.GeometryStrongCrossing
open GeometryStrongReduction

theorem side_comparison {α β γ δ p s ρ μ : ℝ} (hρ : 0<ρ) (hμ : ρ≤μ) (hμu : μ≤1)
    (hp : p≤0.765) (hs : 0≤s) (hβ : β≤0.778) (hγ : γ≤0.778) (hδ : β+δ≤2*0.765)
    (h1 : p-(1-p)*s ≤ μ*α+(1-μ)*β)
    (h2 : 2*p ≤ μ*(α+γ)+(1-μ)*(β+δ)) :
    max (0.778-(0.778-p+(1-p)*s)/ρ) (2*0.765-0.778-2*(0.765-p)/ρ) ≤ α := by
  have hμ0 : 0≤μ := hρ.le.trans hμ
  have hμp : 0<μ := hρ.trans_le hμ
  have hα : 0.778-(0.778-p+(1-p)*s)/μ ≤ α := by
    apply sub_le_comm.mp
    apply (le_div_iff₀ hμp).mpr
    linarith only [h1,mul_le_mul_of_nonneg_left hβ (sub_nonneg.mpr hμu)]
  have hα' : 2*0.765-0.778-2*(0.765-p)/μ ≤ α := by
    apply sub_le_comm.mp
    apply (le_div_iff₀ hμp).mpr
    linarith only [h2,mul_le_mul_of_nonneg_left hγ hμ0,mul_le_mul_of_nonneg_left hδ (sub_nonneg.mpr hμu)]
  exact max_le (le_trans (sub_le_sub_left (div_le_div_of_nonneg_left
    (by linarith [mul_nonneg (show 0≤1-p by linarith) hs]) hρ hμ) _) hα)
    (le_trans (sub_le_sub_left (div_le_div_of_nonneg_left (by linarith) hρ hμ) _) hα')

def point (x y : V) (side : Bool) := if side then x else y
def mass (C : ℝ) (side : Bool) := if side then (1+C)/2 else (1-C)/2

theorem mix_inner (v x y : V) (C : ℝ) (b : Bool) :
    ⟪v,mix x y C⟫ = mass C b*⟪v,point x y b⟫+(1-mass C b)*⟪v,point x y (!b)⟫ := by
  cases b <;> simp only [point,mass,mix,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,inner_add_right,real_inner_smul_right] <;> ring

theorem endpoint_lower {u z : V} (hu : ‖u‖=1) (hz : ‖z‖=1) {s : ℝ}
    (hs : 0≤s) (a : Bool) :
    (1+⟪u,z⟫)/2-(1-(1+⟪u,z⟫)/2)*s ≤ ⟪point u z a,mix u z s⟫ := by
  have htop : ⟪u,z⟫≤1 := by simpa [hu,hz] using real_inner_le_norm u z
  cases a <;> simp only [point,Bool.false_eq_true,if_false,if_true,mix,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu,hz,real_inner_comm u z] <;>
    linarith only [mul_nonneg (sub_nonneg.mpr htop) hs]

theorem endpoint_sum {u z : V} (hu : ‖u‖=1) (hz : ‖z‖=1) (s : ℝ) (a : Bool) :
    ⟪point u z a,mix u z s⟫+⟪point u z (!a),mix u z s⟫ = 1+⟪u,z⟫ := by
  cases a <;> simp [point,mix,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,hz,real_inner_comm u z] <;> ring

structure SideCaps (u z x y : V) : Prop where
  side : ∀ a b, ⟪point u z a,point x y b⟫ ≤ 0.778
  meanAtX : ∀ b, (⟪u,point x y b⟫+⟪z,point x y b⟫)/2 ≤ 0.765
  meanAtU : ∀ a, (⟪point u z a,x⟫+⟪point u z a,y⟫)/2 ≤ 0.765

theorem sides (j : Fin 7) {u z x y : V} (hu : ‖u‖=1) (hz : ‖z‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    {k s C : ℝ} (hk : 1≤k) (hs : s ∈ Set.Icc (0:ℝ) 1) (hc : C ∈ Set.Icc (0:ℝ) 1)
    (hcross : mix x y C = k • mix u z s) (hshort : ⟪x,y⟫ ≤ 0.425) (hcaps : SideCaps u z x y)
    (hrow : (p j:ℝ) ≤ (1+⟪u,z⟫)/2) (a b : Bool) :
    ((row j).2.1:ℝ)/10000 < ⟪point u z a,point x y b⟫ := by
  have d := inputs j hu hz hx hy hk hs hc hcross hshort (hcaps.side true true)
    (hcaps.meanAtX true) (hcaps.meanAtU true) hrow
  have ef := (floors j d.imbalance hc.1 d.upper d.project d.radius).1
  obtain ⟨i,_,_,hC,hE⟩ := real_row j d.imbalance hc.1 d.upper d.project d.radius
  have huC : C<1 := hC.trans_lt (by exact_mod_cast hE.1)
  have hm : (1-C)/2≤mass C b := by cases b <;> simp [mass] <;> linarith [hc.1]
  have hm' : mass C b ≤ 1 := by cases b <;> simp [mass] <;> linarith [hc.1,hc.2]
  have hp : (p j:ℝ)≤0.765 := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr (par_bounds j).2.1
    norm_num [B] at h ⊢
    exact h.le
  apply ef.trans_le (side_comparison (δ:=⟪point u z (!a),point x y (!b)⟫) (by linarith) hm hm' hp hs.1 (hcaps.side a (!b)) (hcaps.side (!a) b) ?_ ?_ ?_)
  · have h := hcaps.meanAtX (!b)
    cases a <;> simp [point] at h ⊢ <;> linarith only [h]
  · rw [← mix_inner,hcross,real_inner_smul_right]
    have hx := endpoint_lower hu hz hs.1 a
    have htop : ⟪u,z⟫≤1 := by simpa [hu,hz] using real_inner_le_norm u z
    have hlow := (Rat.cast_le (K:=ℝ)).mpr (lower_p j)
    norm_num at hlow
    have hnon : 0 ≤ ⟪point u z a,mix u z s⟫ := by
      nlinarith only [hx,hrow,hlow,mul_nonneg (sub_nonneg.mpr htop) (sub_nonneg.mpr hs.2)]
    linarith only [hx,mul_nonneg (sub_nonneg.mpr hk) hnon,mul_nonneg (sub_nonneg.mpr hrow) (by linarith [hs.1] : 0≤1+s)]
  · have hsum := endpoint_sum hu hz s a
    have hm₁ := mix_inner (point u z a) x y C b
    have hm₂ := mix_inner (point u z (!a)) x y C b
    rw [hcross,real_inner_smul_right] at hm₁ hm₂
    have hlow := (Rat.cast_le (K:=ℝ)).mpr (lower_p j)
    norm_num at hlow
    linarith only [hm₁,hm₂,hrow, congrArg (k * ·) hsum,
      mul_nonneg (sub_nonneg.mpr hk) (show 0≤1+⟪u,z⟫ by linarith)]
theorem crossed (j : Fin 7) {u z x y : V} (hu : ‖u‖=1) (hz : ‖z‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    {k s C : ℝ} (hk : 1≤k) (hs : s ∈ Set.Icc (0:ℝ) 1) (hc : C ∈ Set.Icc (0:ℝ) 1)
    (hcross : mix x y C = k • mix u z s) (hshort : ⟪x,y⟫ ≤ 0.425) (hcaps : SideCaps u z x y)
    (hrow : (p j:ℝ) ≤ (1+⟪u,z⟫)/2) : ((row j).2.2:ℝ)/10000 < ⟪x,y⟫ := by
  have d := inputs j hu hz hx hy hk hs hc hcross hshort (hcaps.side true true)
    (hcaps.meanAtX true) (hcaps.meanAtU true) hrow
  have ef := (floors j d.imbalance hc.1 d.upper d.project d.radius).2
  obtain ⟨i,_,_,hC,hE⟩ := real_row j d.imbalance hc.1 d.upper d.project d.radius
  have huC : C<1 := hC.trans_lt (by exact_mod_cast hE.1)
  have den : 0<1-C^2 := by nlinarith only [mul_self_lt_mul_self hc.1 huC]
  apply ef.trans_le
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ den).mpr
  have hr : ‖mix u z s‖^2 ≤ ‖mix x y C‖^2 := by
    rw [hcross,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    nlinarith only [mul_nonneg (show 0≤k^2-1 by nlinarith [sq_nonneg (k-1)]) (sq_nonneg ‖mix u z s‖)]
  rw [mix_norm hu hz,mix_norm hx hy] at hr
  nlinarith only [hr,mul_nonneg (sub_nonneg.mpr hrow) (show 0≤1-s^2 by nlinarith only [mul_self_le_mul_self hs.1 hs.2])]
#print axioms crossed
#print axioms sides
end T20.GeometryStrongCrossing
