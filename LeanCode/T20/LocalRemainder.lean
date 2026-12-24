import Mathlib.Tactic
namespace T20.Remainder

theorem ratio_bound {u w Δ : ℝ} (hw : 0 < w) (hu : 0.61 ≤ u^2)
    (hd : |Δ| ≤ 0.00566) (he : Δ = u^2*(1-w^2)/2) : w < 1.0093 := by
  by_contra! bad
  have hsq : (1.0093:ℝ)^2 ≤ w^2 := (sq_le_sq₀ (by norm_num) hw.le).mpr bad
  have hp := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ w^2-1 by nlinarith)
  have hm := (abs_le.mp hd).1
  nlinarith only [he,hm,hsq,hp]

private theorem coeff {w : ℝ} (hw : 0 < w) (hm : w ≤ 1.0093) :
    1.477 ≤ 2*(w+2)/(w*(1+w)^2) := by
  apply (le_div_iff₀ (mul_pos hw (sq_pos_of_pos (by linarith)))).mpr
  have hsq : (1+w)^2 ≤ (1+(1.0093:ℝ))^2 := (sq_le_sq₀ (by linarith) (by norm_num)).mpr (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hsq hw.le
  have h₂ := mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 1.477*(1+1.0093)^2-2 by norm_num)
  nlinarith only [h₁,h₂]

private theorem complete_square (L q : ℝ) : 1.474*L^2 - 726*q^2 ≤ 1.477*(L+q)^2 := by
  nlinarith only [sq_nonneg (3*L+1477*q),sq_nonneg q]

theorem inverse_chord (u w L q : ℝ) (hu : 0 < u) (hw : 0 < w)
    (hu₂ : 0.61 ≤ u^2) (hd : |L+q| ≤ 0.00566) (he : L+q = u^2*(1-w^2)/2) :
    1/u + (L+q)/u^3 + (1.474*L^2-726*q^2)/u^5 ≤ 1/(u*w) := by
  have hm := ratio_bound hw hu₂ hd he
  have hcoeff := coeff hw hm.le
  have ident : 1/(u*w) = 1/u + (L+q)/u^3 + (2*(w+2)/(w*(1+w)^2))*(L+q)^2/u^5 := by
    rw [he]
    field_simp [hu.ne',hw.ne',show 1+w ≠ 0 by linarith] <;> ring
  rw [ident]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (pow_nonneg hu.le 5)
  exact (complete_square L q).trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

theorem displacement (D δ : ℝ) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hr : δ < 0.00566)
    (rough : D ≤ 3*δ^2/6.64) (sharp : D*(6.64-D/2) ≤ δ^2) :
    D < 0.000005 := by
  have hs : δ^2 < (0.00566:ℝ)^2 := (sq_lt_sq₀ hδ (by norm_num)).mpr hr
  have rough' := (le_div_iff₀ (by norm_num : (0:ℝ) < 6.64)).mp rough
  have hu : D < 6.64 := by nlinarith only [rough',hs]
  by_contra! bad
  have hb := mul_nonneg (sub_nonneg.mpr bad) (show 0 ≤ 6.64-(D+0.000005)/2 by linarith)
  nlinarith only [hs,sharp,hb]

theorem local_growth {D E E₀ Q : ℝ} (hd : 0 ≤ D) (hsmall : D ≤ 0.000005)
    (hQ : 0.010*D ≤ Q) (hE : Q-(250+726*1.75)*D^2 ≤ E-E₀) :
    E₀+0.002*D ≤ E := by
  nlinarith only [hQ,hE, mul_nonneg hd (sub_nonneg.mpr hsmall),hd]
#print axioms inverse_chord
end T20.Remainder
