import Mathlib.Tactic
namespace T20.FaceEdge
noncomputable def taylor (x : ℝ) := 1+x/2+3*x^2/8+5*x^3/16
theorem cubic_minorant (c t r a : ℝ) (hc : c<1) (hr : 0<r) (ch : r^2=2-2*t)
    (ha : a^2*(2-2*c)≤1) (dom : -(1/2:ℝ) ≤ (t-c)/(1-c) ∧ (t-c)/(1-c) ≤ 1/2) :
    a/2*taylor ((t-c)/(1-c)) ≤ r⁻¹/2 := by
  let x := (t-c)/(1-c)
  have hx : -(1/2:ℝ) ≤ x ∧ x ≤ 1/2 := dom
  have eq : x*(1-c) = t-c := div_mul_cancel₀ _ (sub_ne_zero.mpr hc.ne')
  have g : r^2=(2-2*c)*(1-x) := by nlinarith only [eq,ch]
  have rem : 0 ≤ 35/64+7/32*x+x^2*(35/256+25/256*x) := by
    have h : 0 ≤ 35/256+25/256*x := by linarith [hx.1]
    nlinarith only [mul_nonneg (sq_nonneg x) h,hx.1]
  have poly : 1-(1-x)*(taylor x)^2 = x^4*(35/64+7/32*x+x^2*(35/256+25/256*x)) := by unfold taylor; ring
  have p : (1-x)*(taylor x)^2 ≤ 1 := by linarith [mul_nonneg (show 0≤x^4 by positivity) rem]
  have pp : 0 ≤ (1-x)*(taylor x)^2 := mul_nonneg (by linarith [hx.2]) (sq_nonneg _)
  have prod := mul_le_mul_of_nonneg_right ha pp
  have rss : (a*taylor x*r)^2 ≤ 1 := by
    calc
      _ = (a^2*(2-2*c))*((1-x)*(taylor x)^2) := by rw [mul_pow,mul_pow,g]; ring
      _ ≤ 1 := (prod.trans (by simpa using p))
  have hh : a*taylor x*r ≤ 1 := le_of_sq_le_sq (by simpa using rss) (by norm_num)
  have hl := (le_div_iff₀ hr).mpr hh
  change a/2*taylor x ≤ _
  rw [← one_div]; linarith
#print axioms cubic_minorant
end T20.FaceEdge
