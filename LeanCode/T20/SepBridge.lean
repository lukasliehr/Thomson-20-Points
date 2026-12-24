import T20.SepTaylor

/-! Positive multiplier and clearing both cubed chord denominators. -/
open Real
noncomputable section
namespace T20.Separation

def pairT (x : ℝ) := 1-x^2/2
def checkSide (x y t : ℝ) :=
  -((2+2*t-(pairT x+pairT y)^2)*(2-2*t-(pairT x-pairT y)^2))

def price (w : AnchorWitness) (lo f₀ x y t : ℝ) :=
  let r := pairT x
  let s := pairT y
  x^3*y^3*((1+w.c*(1+t))*taylor lo f₀ t + w.base t - 150.881568334 +
      18*w.lin t r s) +
    18*(x^2*y^3 + y^2*x^3 + w.c*((s-t*r)*y^3 + (r-t*s)*x^3)) -
    1/10^10

theorem chord_mem {r b d : ℝ} (hr : r ∈ Set.Icc (-1:ℝ) b)
    (hb : b < 1) (hd : d^2 ≤ 2-2*b) :
    √(2-2*r) ∈ Set.Icc d 2 ∧ pairT (√(2-2*r)) = r := by
  have hp : 0 < 2-2*r := by linarith [hr.2]
  exact ⟨⟨Real.le_sqrt_of_sq_le (by linarith [hr.2]),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [hr.1]⟩⟩,
    by rw [pairT,Real.sq_sqrt hp.le]; ring⟩

theorem clear_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (c a b L : ℝ) :
    x^3*y^3 * (x⁻¹ + y⁻¹ + L + c*(a*x⁻¹^3+b*y⁻¹^3)) =
    x^3*y^3*L + (x^2*y^3+y^2*x^3 + c*(a*y^3+b*x^3)) := by
  field_simp
  ring

theorem price_le (w : AnchorWitness) (lo f₀ r s t : ℝ)
    (hl : lo ≤ t) (ht : t < 1) (hr : r < 1) (hs : s < 1)
    (hf : (2-2*lo)*f₀^2 ≤ 1) (hc : 0 ≤ 1+w.c*(1+t)) :
    price w lo f₀ (√(2-2*r)) (√(2-2*s)) t <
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

theorem rectangle (w : AnchorWitness) (lo hi f₀ d : ℝ)
    (hlo : -1 < lo) (hhi : hi < 1) (hc : 0 ≤ w.c)
    (hf : (2-2*lo)*f₀^2 ≤ 1) (hd : d^2 ≤ 2-2*hi)
    (he : ∀ x ∈ Set.Icc d 2, ∀ y ∈ Set.Icc d 2, ∀ t ∈ Set.Icc lo hi,
      checkSide x y t ≤ 0 → 0 ≤ price w lo f₀ x y t) :
    w.rectangles lo hi hi := by
  intro t ht r hr s hs ha hb
  exact
    let ⟨hr', er⟩ := chord_mem hr hhi hd
    let ⟨hs', es⟩ := chord_mem hs hhi hd
    have hg := he _ hr' _ hs' t ht (by rw [checkSide, er, es]; exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)))
    pos_of_mul_pos_right (hg.trans_lt (price_le w lo f₀ r s t ht.1
      (ht.2.trans_lt hhi) (hr.2.trans_lt hhi) (hs.2.trans_lt hhi) hf
      (add_nonneg zero_le_one (mul_nonneg hc (by linarith [ht.1])))))
      (by positivity)
end T20.Separation

