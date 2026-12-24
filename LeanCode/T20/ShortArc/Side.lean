import T20.ShortArc.Affine
open scoped RealInnerProductSpace
noncomputable section
namespace T20.ShortArc
open GeometryStrongReduction GeometryStrongCrossing

theorem inputs_at {pj : ℝ} (hp : 0.7125 ≤ pj) {u z x y : V} (hu : ‖u‖=1) (hz : ‖z‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    {k s C : ℝ} (hk : 1≤k) (hs : s ∈ Set.Icc (0:ℝ) 1) (hc : C ∈ Set.Icc (0:ℝ) 1)
    (hcross : mix x y C = k • mix u z s)
    (hshort : ⟪x,y⟫ ≤ 0.425) (hside : ⟪u,x⟫ ≤ 0.778)
    (hmx : (⟪u,x⟫+⟪z,x⟫)/2 ≤ 0.765) (hmu : (⟪u,x⟫+⟪u,y⟫)/2 ≤ 0.765)
    (hrow : pj ≤ (1+⟪u,z⟫)/2) : RealInputs pj s C := by
  let r := ‖mix u z s‖^2
  let e := 0.765+0.013*s
  let R := (1+⟪u,z⟫)/2
  have hR : R≤1 := by
    have h : ⟪u,z⟫≤1 := by simpa [hu,hz] using real_inner_le_norm u z
    dsimp [R]; linarith
  have hss : s^2 ≤ 1 := by nlinarith only [mul_self_le_mul_self hs.1 hs.2]
  have rE : r = R+(1-R)*s^2 := mix_norm hu hz s
  have hr : 0.7125≤r := by
    change pj ≤ R at hrow
    linarith only [hp,hrow,rE,mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg s)]
  have hrr : pj+(1-pj)*s^2 ≤ r := by
    change pj ≤ R at hrow
    linarith only [rE,mul_nonneg (sub_nonneg.mpr hrow) (sub_nonneg.mpr hss)]
  have hn : ‖mix x y C‖^2=k^2*r := by rw [hcross,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hc2 : C^2≤1 := by nlinarith only [mul_self_le_mul_self hc.1 hc.2]
  have hv : k^2*r ≤ 0.7125+0.2875*C^2 := by
    rw [← hn,mix_norm hx hy]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hshort) (sub_nonneg.mpr hc2)]
  have hkk : k < 1.2 := by
    refine lt_of_not_ge fun h => ?_
    nlinarith only [hv,hc2,mul_le_mul (mul_self_le_mul_self (by norm_num : (0:ℝ)≤1.2) h) hr
      (by norm_num : (0:ℝ)≤0.7125) (mul_self_nonneg k)]
  have he : e ≤ 0.778 := by dsimp [e]; linarith [hs.2]
  have hke : k*e < 1 := by linarith only [hkk,mul_le_mul_of_nonneg_left he (by linarith : 0≤k)]
  have hbx := mix_side u z x hs hside hmx
  change ⟪mix u z s,x⟫≤e at hbx
  have hev := heavy_relation hx hy C
  rw [hn,hcross,real_inner_smul_left] at hev
  have hw : C*(1-k*e) ≤ k*e-k^2*r := by
    linarith only [hev,mul_le_mul_of_nonneg_left hbx (mul_nonneg (show 0≤1+C by linarith [hc.1]) (by linarith : 0≤k))]
  have ha := mix_side x y u hc ((real_inner_comm _ _).trans_le hside)
    (by simpa only [real_inner_comm x u,real_inner_comm y u] using hmu)
  rw [hcross,real_inner_smul_left,heavy_dot hu s] at ha
  change k*(R+(1-R)*s) ≤ 0.765+0.013*C at ha
  change pj≤R at hrow
  have proj : pj+(1-pj)*s ≤ 0.765+0.013*C := by
    linarith only [ha,mul_nonneg (sub_nonneg.mpr hk) (show 0≤R+(1-R)*s by linarith [mul_nonneg (sub_nonneg.mpr hR) hs.1]),
      mul_nonneg (sub_nonneg.mpr hrow) (sub_nonneg.mpr hs.2)]
  have quarter : s<1/4 := by
    nlinarith only [proj,hc.2,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hs.2)]
  exact ⟨⟨hs.1,quarter⟩, le_trans (decrease hk hr he hke hw) (sub_le_sub_left hrr e),proj,
    by linarith only [hrr,hv,mul_nonneg (show 0≤k^2-1 by nlinarith [sq_nonneg (k-1)]) (by linarith : 0≤r)]⟩

#print axioms inputs_at
end T20.ShortArc
