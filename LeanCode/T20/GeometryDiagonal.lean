import Mathlib.Tactic

/-! Exact rational inequalities for the two crossing diagonals of section 5. -/
noncomputable section
namespace T20.GeometryDiagonal

def wlen (r a : ℝ) := r+(1-r)*a^2
def heavy (r a : ℝ) := r+(1-r)*a
def test (r a : ℝ) := 0.7125 * (heavy r a)^2 - 0.778^2 * wlen r a

theorem test_increasing {r a : ℝ} (hr : r ∈ Set.Icc (0.7125:ℝ) 1)
    (ha : a ∈ Set.Icc (0.267:ℝ) 1) : 0 < test r a := by
  have eff : 0 < 2*0.7125*r + (0.7125*(1-r) - 0.778^2)*(a+0.267) := by
    nlinarith [hr.1, hr.2, ha.1, ha.2,
      mul_nonneg (show 0 ≤ 0.778^2 - 0.7125*(1-r) by linarith [hr.1])
        (show 0 ≤ 2-(a+0.267) by linarith [ha.2])]
  have mono : test r 0.267 ≤ test r a := by
    unfold test heavy wlen
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.2)
      (sub_nonneg.mpr ha.1)) eff.le]
  refine lt_of_lt_of_le ?_ mono
  unfold test heavy wlen
  linarith only [sq_nonneg (r-0.7125), hr.1]

theorem diagonal_hi {u a L R : ℝ} (hu : u ≤ 1)
    (hL : L^2 = wlen ((1+u)/2) a) (hR : 0.7125 ≤ R^2)
    (hp : (L*R)^2 ≤ 0.778^2) : u ≤ 0.700 := by
  have h := mul_le_mul_of_nonneg_left hR (sq_nonneg L)
  unfold wlen at hL
  linarith only [h, hL, hp, mul_nonneg (show 0 ≤ 1-(1+u)/2 by linarith) (sq_nonneg a)]

theorem barycentric_sq {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) (0.267^2)) (hy : y ∈ Set.Icc (0:ℝ) (0.267^2)) :
    (0.7125 + 0.1388*(x+y+x*y))^2 ≤ (0.7125 + 0.2875*x) * (0.7125 + 0.2875*y) := by
  have hxy : x*y ≤ 0.267^2*(x+y)/2 := by
    linarith [mul_le_mul_of_nonneg_left hx.2 hy.1, mul_le_mul_of_nonneg_left hy.2 hx.1]
  have hs : (x+y+x*y)^2 ≤ (2*0.267^2)*(1+0.267^2/2)^2*(x+y) := by
    have hx0 : 0 ≤ x+y+x*y := add_nonneg (add_nonneg hx.1 hy.1) (mul_nonneg hx.1 hy.1)
    refine le_trans (pow_le_pow_left₀ hx0 (show x+y+x*y ≤ (1+0.267^2/2)*(x+y) by linarith) 2) ?_
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hx.2 hy.2) (add_nonneg hx.1 hy.1)]
  linarith only [hxy, hs, hx.1, hy.1]

theorem side_numeric (a b : ℝ) :
    0.778-0.7125 ≤ (0.778 - 0.435)/4 * (1-a)*(1-b) + 0.1388*(a^2+b^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (7267*(a+b)-3430)]

theorem weighted_ineq (s x : ℝ) :
    x*(s-0.7125) ≤ 0.1388*x^2 + (s-0.7125)^2/(4*0.1388) := by
  field_simp
  linarith only [sq_nonneg (2*0.1388*x-(s-0.7125))]

theorem base_bound {u a L : ℝ} (hu : u ∈ Set.Icc (0.425:ℝ) 1)
    (hL : L^2 = wlen ((1+u)/2) a) : 0.7125 ≤ L^2 := by
  unfold wlen at hL
  linarith only [hL, hu.1, mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg a)]

theorem sharp_bound {u a L : ℝ} (hu : u ∈ Set.Icc (0.425:ℝ) 1)
    (ha : a^2 ≤ 0.267^2) (hL : L^2 = wlen ((1+u)/2) a) :
    0.7125 + 0.2875*a^2 + (1-0.267^2)/2 * (u-0.425) ≤ L^2 := by
  unfold wlen at hL
  linarith only [hL, mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr ha)]

theorem product_tangent {x y u v T : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : x ∈ Set.Icc (0:ℝ) (0.267^2)) (hy : y ∈ Set.Icc (0:ℝ) (0.267^2))
    (ht : T ∈ Set.Icc (0:ℝ) 0.778)
    (h1 : (0.7125 + 0.2875*x + (1-0.267^2)/2*u) *
          (0.7125 + 0.2875*y + (1-0.267^2)/2*v) ≤ T^2) :
    0.7125 + 0.1388*(x+y+x*y) + 0.850/4*(u+v) ≤ T := by
  have lb : (0.7125 + 0.1388*(x+y+x*y))^2 + 0.778*0.850/2*(u+v) ≤ T^2 := by
    linarith only [barycentric_sq hx hy, h1, hu, hv, mul_nonneg hu hv,
      mul_nonneg hx.1 hv, mul_nonneg hy.1 hu]
  have hle : 0.7125 + 0.1388*(x+y+x*y) ≤ T :=
    le_of_sq_le_sq (by linarith only [lb, hu, hv]) ht.1
  linarith only [lb, mul_le_mul_of_nonneg_left
    (show T + (0.7125 + 0.1388*(x+y+x*y)) ≤ 2*0.778 by linarith [ht.2])
    (sub_nonneg.mpr hle)]

def penalty (s : ℝ) := s-0.7125+(s-0.7125)^2/(4*0.1388)

def weighted (a b p q r s : ℝ) := (1+a)*(1+b)*p + (1+a)*(1-b)*q +
  (1-a)*(1+b)*r + (1-a)*(1-b)*s

theorem penalty_bound (a b p q r s : ℝ) :
    weighted a b p q r s ≤
      4*0.7125 + 4*0.1388*(a^2+b^2+a^2*b^2) + penalty p + penalty q + penalty r + penalty s := by
  unfold weighted penalty
  linear_combination weighted_ineq p ((1+a)*(1+b)-1) + weighted_ineq q ((1+a)*(1-b)-1) +
    weighted_ineq r ((1-a)*(1+b)-1) + weighted_ineq s ((1-a)*(1-b)-1)

theorem side_ge {a b p q r s : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hq : q ≤ 0.778) (hr : r ≤ 0.778) (hs : s ≤ 0.778)
    (hl : 4*(0.7125 + 0.1388*(a^2+b^2)) ≤ weighted a b p q r s) : 0.435 ≤ p := by
  have ha' := abs_lt.mp ha
  have hb' := abs_lt.mp hb
  unfold weighted at hl
  by_contra! hp
  linarith only [hl, side_numeric (-a) (-b),
    mul_lt_mul_of_pos_left hp (mul_pos (by linarith [ha'.1] : 0 < 1+a)
      (by linarith [hb'.1] : 0 < 1+b)),
    mul_le_mul_of_nonneg_left hq (mul_nonneg (by linarith [ha'.1] : 0 ≤ 1+a)
      (sub_nonneg.mpr hb'.2.le)),
    mul_le_mul_of_nonneg_left hr (mul_nonneg (sub_nonneg.mpr ha'.2.le)
      (by linarith [hb'.1] : 0 ≤ 1+b)),
    mul_le_mul_of_nonneg_left hs (mul_nonneg (sub_nonneg.mpr ha'.2.le)
      (sub_nonneg.mpr hb'.2.le))]

theorem tangent {u v a b L R : ℝ}
    (hu : u ∈ Set.Icc (0.425:ℝ) 1) (hv : v ∈ Set.Icc (0.425:ℝ) 1)
    (hL : L^2 = wlen ((1+u)/2) a) (hR : R^2 = wlen ((1+v)/2) b)
    (ha : a^2 ≤ 0.267^2) (hb : b^2 ≤ 0.267^2) (ht : L*R ∈ Set.Icc (0:ℝ) 0.778) :
    0.7125 + 0.1388*(a^2+b^2+a^2*b^2) + 0.850/4*(u+v-2*0.425) ≤ L*R := by
  rw [show u+v-2*0.425 = (u-0.425)+(v-0.425) by ring]
  refine product_tangent (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hv.1)
    ⟨sq_nonneg _, ha⟩ ⟨sq_nonneg _, hb⟩ ht ?_
  exact (mul_le_mul (sharp_bound hu ha hL) (sharp_bound hv hb hR)
    (by have := sub_nonneg.mpr hv.1; positivity) (sq_nonneg _)).trans_eq (mul_pow L R 2).symm

theorem weight_small {u a L R : ℝ}
    (hu : u ∈ Set.Icc (0.425:ℝ) 1) (ha : |a| ≤ 1)
    (hL : L^2 = wlen ((1+u)/2) a) (hR : 0.7125 ≤ R^2)
    (hU : R * heavy ((1+u)/2) |a| ≤ 0.778 * L)
    (hR0 : 0 ≤ R) : |a| < 0.267 := by
  refine lt_of_not_ge fun h => ?_
  have hx := test_increasing
    (show (1+u)/2 ∈ Set.Icc (0.7125:ℝ) 1 from
      ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (show |a| ∈ Set.Icc (0.267:ℝ) 1 from ⟨h,ha⟩)
  have hn : 0 ≤ heavy ((1+u)/2) |a| :=
    add_nonneg (by linarith [hu.1]) (mul_nonneg (by linarith [hu.2]) (abs_nonneg _))
  have hw : wlen ((1+u)/2) |a| = L^2 := by simpa [wlen] using hL.symm
  rw [test, hw] at hx
  linarith only [hx, pow_le_pow_left₀ (mul_nonneg hR0 hn) hU 2,
    mul_le_mul_of_nonneg_right hR (sq_nonneg (heavy ((1+u)/2) |a|))]

theorem all_sides {a b p q r s : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hp : p ≤ 0.778) (hq : q ≤ 0.778) (hr : r ≤ 0.778) (hs : s ≤ 0.778)
    (hl : 4*(0.7125 + 0.1388*(a^2+b^2)) ≤ weighted a b p q r s) :
    0.435 ≤ p ∧ 0.435 ≤ q ∧ 0.435 ≤ r ∧ 0.435 ≤ s := by
  refine ⟨side_ge ha hb hq hr hs hl, side_ge ha (by rwa [abs_neg] : |-b| < 1) hp hs hr ?_,
    side_ge (by rwa [abs_neg] : |-a| < 1) hb hs hp hq ?_,
    side_ge (by rwa [abs_neg] : |-a| < 1) (by rwa [abs_neg] : |-b| < 1) hr hq hp ?_⟩
  all_goals (unfold weighted at hl ⊢; linarith only [hl])
end T20.GeometryDiagonal
