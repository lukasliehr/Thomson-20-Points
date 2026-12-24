import T20.GeometryStrongReduction

open scoped RealInnerProductSpace
noncomputable section
namespace T20.GeometryStrongReduction

def mix (x y : V) (s : ℝ) : V := ((1+s)/2) • x + ((1-s)/2) • y

theorem mix_norm {x y : V} (hx : ‖x‖=1) (hy : ‖y‖=1) (s : ℝ) :
    ‖mix x y s‖^2 = (1+⟪x,y⟫)/2 + (1-(1+⟪x,y⟫)/2)*s^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [mix,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx,hy,real_inner_comm y x]
  ring

theorem heavy_relation {x y : V} (hx : ‖x‖=1) (hy : ‖y‖=1) (s : ℝ) :
    (1+s)*⟪mix x y s,x⟫ = ‖mix x y s‖^2+s := by
  rw [mix_norm hx hy]
  simp only [mix, inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hx,real_inner_comm y x]
  ring

theorem mix_side (u z x : V) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hside : ⟪u,x⟫ ≤ 0.778) (hmean : (⟪u,x⟫+⟪z,x⟫)/2 ≤ 0.765) :
    ⟪mix u z s,x⟫ ≤ 0.765+0.013*s := by
  simp only [mix,inner_add_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left hmean (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hside hs.1]

theorem decrease {k c e r : ℝ} (hk : 1 ≤ k) (hr : 0.7125 ≤ r)
    (he : e ≤ 0.778) (hke : k*e < 1) (hw : c*(1-k*e) ≤ k*e-k^2*r) :
    c*(1-e) ≤ e-r := by
  have h₁ : 0 ≤ 1-e := by linarith
  have h₂ : 1.222 ≤ 1+k*(1-e) := by linarith only [mul_nonneg (sub_nonneg.mpr hk) h₁,he]
  have h₃ : 0 ≤ r*(1+k*(1-e))-e := by
    nlinarith only [mul_le_mul hr h₂ (by norm_num : (0:ℝ) ≤ 1.222) (by linarith : 0 ≤ r),he]
  apply le_of_mul_le_mul_left (a:=1-k*e) _ (sub_pos.mpr hke)
  linarith only [mul_le_mul_of_nonneg_right hw h₁, mul_nonneg (sub_nonneg.mpr hk) h₃]

/-- In the orientation where X and U receive the greater weights, a crossed
noncontact and two certified side bounds imply the strict missing-edge ceiling. -/
theorem missing_contact_product {u z x y : V} (hu : ‖u‖=1) (hz : ‖z‖=1)
    (hx : ‖x‖=1) (hy : ‖y‖=1) {k s c : ℝ} (hk : 1≤k)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hcross : mix x y c = k • mix u z s)
    (hshort : ⟪x,y⟫ ≤ 0.425) (hside : ⟪u,x⟫ ≤ 0.778)
    (hmean : (⟪u,x⟫+⟪z,x⟫)/2 ≤ 0.765) : ⟪u,z⟫ < 0.445 := by
  by_contra! H
  let r := (1+⟪u,z⟫)/2 + (1-(1+⟪u,z⟫)/2)*s^2
  let e := 0.765+0.013*s
  have htop : ⟪u,z⟫ ≤ 1 := by simpa [hu,hz] using real_inner_le_norm u z
  have hr : 0.7225 ≤ r := by
    dsimp [r]
    linarith only [H, mul_nonneg (show 0≤1-(1+⟪u,z⟫)/2 by linarith) (sq_nonneg s)]
  have hn : ‖mix x y c‖^2 = k^2*r := by
    rw [hcross,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mix_norm hu hz]
  have hc2 : c^2 ≤ 1 := by nlinarith only [mul_self_le_mul_self hc.1 hc.2]
  have hv : k^2*r ≤ 0.7125+0.2875*c^2 := by
    rw [← hn,mix_norm hx hy]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hshort) (sub_nonneg.mpr hc2)]
  have hkk : k < 1.2 := by
    refine lt_of_not_ge fun h => ?_
    nlinarith only [hv, hc2, mul_le_mul (mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1.2) h) hr
      (by norm_num : (0:ℝ) ≤ 0.7225) (mul_self_nonneg k)]
  have he : e ≤ 0.778 := by dsimp [e]; linarith [hs.2]
  have hke : k*e < 1 := by nlinarith only [hkk, mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ k)]
  have hb := mix_side u z x ⟨hs.1,by linarith [hs.2]⟩ hside hmean
  change ⟪mix u z s,x⟫ ≤ e at hb
  have hev := heavy_relation hx hy c
  rw [hn,hcross,real_inner_smul_left] at hev
  have hw : c*(1-k*e) ≤ k*e-k^2*r := by
    linarith only [hev,mul_le_mul_of_nonneg_left hb (mul_nonneg (show 0 ≤ 1+c by linarith [hc.1]) (by linarith : 0≤k))]
  have hrr : r ≤ 0.7125+0.2875*c^2 := by
    linarith only [hv,mul_nonneg (show 0 ≤ k^2-1 by nlinarith [sq_nonneg (k-1)]) (by linarith : 0≤r)]
  have hfinal := missing_ceiling hs hc.1 (decrease (r:=r) hk (by linarith only [hr]) he hke hw) hrr
  exact (not_lt_of_ge H) hfinal

#print axioms missing_contact_product
end T20.GeometryStrongReduction
