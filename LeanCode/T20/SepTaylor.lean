import T20.SepBands


open Real
noncomputable section
namespace T20.Separation

theorem coul_pos {t : ℝ} (ht : t < 1) : 0 < coul t :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))

theorem coul_sq {t : ℝ} (ht : t < 1) : (2-2*t) * coul t ^ 2 = 1 := by
  rw [coul, inv_pow, Real.sq_sqrt (by linarith : 0 ≤ 2-2*t)]
  exact mul_inv_cancel₀ (by linarith)

def cubic (z : ℝ) := 1 + z/2 + 3*z^2/8 + 5*z^3/16
def taylor (lo f₀ t : ℝ) := f₀ * cubic ((t-lo)/(1-lo))

theorem cubic_bound {z : ℝ} (hz : 0 ≤ z) : (1-z)*cubic z^2 ≤ 1 := by
  have h : 0 ≤ z^4*(140+56*z+35*z^2+25*z^3)/256 := by positivity
  unfold cubic
  linarith only [h]

theorem taylor_le {lo f₀ t : ℝ} (hl : lo ≤ t) (ht : t < 1)
    (hf : (2-2*lo)*f₀^2 ≤ 1) :
    taylor lo f₀ t ≤ coul t := by
  have h0 : 0 < 1-lo := sub_pos.mpr (hl.trans_lt ht)
  have z : 0 ≤ (t-lo)/(1-lo) := div_nonneg (sub_nonneg.mpr hl) h0.le
  have e : 2-2*t = (2-2*lo)*(1-(t-lo)/(1-lo)) := by
    field_simp
    ring
  exact le_of_sq_le_sq (le_of_mul_le_mul_left (a := 2-2*t)
    (calc
      _ = ((2-2*lo)*f₀^2)*((1-(t-lo)/(1-lo))*cubic ((t-lo)/(1-lo))^2) := by
        rw [taylor, e]; ring
      _ ≤ 1 * 1 := mul_le_mul hf (cubic_bound z)
        (mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ h0).mpr (by linarith))) (sq_nonneg _))
        zero_le_one
      _ = _ := by rw [one_mul, coul_sq ht]) (by linarith : 0 < 2-2*t))
    (coul_pos ht).le
end T20.Separation
