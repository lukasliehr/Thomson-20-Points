import T20.SepAnchors

open scoped RealInnerProductSpace
noncomputable section
namespace T20.GeometryStrongReduction

/-- The real crossing inequalities from Section 19 already exclude .445 on the
entire imbalance interval. The quadratic comparison avoids a subdivision. -/
theorem missing_ceiling {u s c : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 ≤ c)
    (he : c*(1-(0.765+0.013*s)) ≤
      0.765+0.013*s - ((1+u)/2 + (1-(1+u)/2)*s^2))
    (hr : (1+u)/2 + (1-(1+u)/2)*s^2 ≤ 0.7125+0.2875*c^2) :
    u < 0.445 := by
  refine lt_of_not_ge fun hu => ?_
  have hs2 : s^2 ≤ 1 := by nlinarith only [mul_self_le_mul_self hs.1 hs.2]
  have hl := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hs2)
  have hm : c < 0.183 := by
    refine lt_of_not_ge fun hn => ?_
    have hh := mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ 1-(0.765+0.013*s) by linarith [hs.2])
    nlinarith only [hh, he, hl, sq_nonneg (s-0.028), hs.1]
  nlinarith only [hr, hl, sq_nonneg s, mul_self_le_mul_self hc hm.le]

/-- A supporting normal above .805 for both endpoints forces the stated edge floor. -/
theorem support_pair {x y n : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hn : ‖n‖ = 1)
    (hxn : 0.805 < ⟪x,n⟫) (hyn : 0.805 < ⟪y,n⟫) : 0.29605 < ⟪x,y⟫ := by
  have h := Separation.inner_sq_le (x+y) n
  rw [inner_add_left, norm_add_sq_real, hx, hy, hn] at h
  nlinarith only [h, mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 0.805+0.805) (add_lt_add hxn hyn)]

/-- The common-neighbor and matching floors on the two endpoints force the
Section 19 bound for the opposite pair. -/
theorem opposite_pair {x y a b : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hcap : ⟪a,b⟫ ≤ 0.778)
    (hxmean : 0.29605+0.425 ≤ ⟪a,x⟫+⟪b,x⟫)
    (hymean : 0.29605+0.425 ≤ ⟪a,y⟫+⟪b,y⟫) : -0.708 < ⟪x,y⟫ := by
  have h := Separation.inner_sq_le (a+b) (x+y)
  rw [inner_add_right, inner_add_left, inner_add_left, norm_add_sq_real, norm_add_sq_real, ha, hb, hx, hy] at h
  have ht : 0 ≤ 2+2*⟪x,y⟫ := by nlinarith only [norm_add_sq_real x y, hx, hy, sq_nonneg ‖x+y‖]
  have hu := mul_le_mul_of_nonneg_right hcap ht
  have hl := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.29605+0.425+(0.29605+0.425))
    (add_le_add hxmean hymean)
  nlinarith only [h,hl,hu]

theorem far_pair {x y n : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hn : ‖n‖ = 1)
    (hxn : ⟪x,n⟫ ≤ -0.851) (hyn : ⟪y,n⟫ ≤ -0.851) : 0.445 < ⟪x,y⟫ := by
  have h := Separation.inner_sq_le (x+y) n
  rw [inner_add_left, norm_add_sq_real, hx, hy, hn] at h
  have hl := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1.702)
    (show 1.702 ≤ -(⟪x,n⟫+⟪y,n⟫) by linarith only [hxn,hyn])
  nlinarith only [h,hl]

#print axioms missing_ceiling
#print axioms opposite_pair
end T20.GeometryStrongReduction
