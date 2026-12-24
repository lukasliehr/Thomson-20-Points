import T20.SepInterpolate
open Real
noncomputable section
namespace T20.Separation
theorem price_unshifted_le (w : AnchorWitness) (lo f₀ r s t : ℝ)
    (hl : lo ≤ t) (ht : t < 1) (hr : r < 1) (hs : s < 1)
    (hf : (2-2*lo)*f₀^2 ≤ 1) (hc : 0 ≤ 1+w.c*(1+t)) :
    price w lo f₀ (√(2-2*r)) (√(2-2*s)) t + 1/10^10 ≤
      (√(2-2*r))^3 * (√(2-2*s))^3 * w.point t r s := by
  have e (z : ℝ) (hz : z < 1) : pairT (√(2-2*z)) = z := by
    rw [pairT, Real.sq_sqrt (by linarith : 0 ≤ 2-2*z)]
    ring
  simp only [price, e r hr, e s hs, AnchorWitness.point]
  have hx : 0 < √(2-2*r) := Real.sqrt_pos.mpr (by linarith)
  exact
    have hy : 0 < √(2-2*s) := Real.sqrt_pos.mpr (by linarith)
    have he := clear_eq hx hy w.c (s-t*r) (r-t*s) (w.lin t r s)
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (taylor_le hl ht hf) hc)
      (mul_nonneg (pow_nonneg hx.le 3) (pow_nonneg hy.le 3))
    by rw [show coul r = (√(2-2*r))⁻¹ by rfl,show coul s = (√(2-2*s))⁻¹ by rfl]
       linarith only [hb,he]

theorem interpolated_rectangle (a b : AnchorWitness) (lo hi f₀ d : ℝ)
    (hlo : -1 < lo) (hhi : hi < 1) (ha : 0 ≤ a.c) (hb : 0 ≤ b.c)
    (hf : (2-2*lo)*f₀^2 ≤ 1) (hd : d^2 ≤ 2-2*hi)
    (he : ∀ x ∈ Set.Icc d 2, ∀ y ∈ Set.Icc d 2, ∀ t ∈ Set.Icc lo hi,
      checkSide x y t ≤ 0 →
      0 < (hi-t)*(price a lo f₀ x y t + 1/10^10) + (t-lo)*(price b lo f₀ x y t + 1/10^10)) :
    InterpolatedRect a b lo hi := by
  intro t ht r hr s hs hp hm
  obtain ⟨xr,er⟩ := chord_mem hr hhi hd
  obtain ⟨ys,es⟩ := chord_mem hs hhi hd
  have hh := he _ xr _ ys t ht (by rw [checkSide,er,es]; exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hm)))
  have row (w : AnchorWitness) (hw : 0 ≤ w.c) :=
    price_unshifted_le w lo f₀ r s t ht.1 (ht.2.trans_lt hhi) (hr.2.trans_lt hhi)
      (hs.2.trans_lt hhi) hf (add_nonneg zero_le_one (mul_nonneg hw (by linarith [ht.1])))
  have h := hh.trans_le (add_le_add (mul_le_mul_of_nonneg_left (row a ha) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (row b hb) (sub_nonneg.mpr ht.1)))
  exact pos_of_mul_pos_right (a:=(√(2-2*r))^3 * (√(2-2*s))^3)
    (by convert h using 1 <;> ring) (by positivity)
end T20.Separation
