import T20.SpokeChecks
import T20.GeometryC11Majorant
import T20.GeometryC11Angle
namespace T20.Spoke
open Real GeometryC11Majorant
noncomputable section

theorem cos_domain {u v w : ℝ} (hu : Interval 0.2736 0.778 u) (hv : Interval 0.2736 0.778 v)
    (f : Feasible u v w) :
    (w-u*v)/sqrt ((1-u^2)*(1-v^2)) ∈ Set.Icc (-1:ℝ) 1 := by
  have pu : 0<1-u^2 := by unfold Interval at hu;nlinarith only [hu.1,hu.2,mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤0.778+u by linarith [hu.1])]
  have pv : 0<1-v^2 := by unfold Interval at hv;nlinarith only [hv.1,hv.2,mul_nonneg (sub_nonneg.mpr hv.2) (show 0≤0.778+v by linarith [hv.1])]
  have p := mul_pos pu pv
  have sq : (w-u*v)^2 ≤ (1-u^2)*(1-v^2) := by unfold Feasible at f;linarith only [f]
  have abs := (Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using sq : |w-u*v|^2≤_))
  rw [abs_le] at abs
  exact ⟨(le_div_iff₀ (Real.sqrt_pos.mpr p)).mpr (by linarith only [abs.1]),
    (div_le_iff₀ (Real.sqrt_pos.mpr p)).mpr (by linarith only [abs.2])⟩

theorem chord_lower {x l r a b : ℝ} (hx : x∈Set.Icc (-1:ℝ) 1) (lt : l<r) (top : r≤1)
    (h : x∈Set.Icc l r) (hl : a ≤ GeometryC11Angle.angle l) (hr : b ≤ GeometryC11Angle.angle r) :
    a*(r-x)+b*(x-l) ≤ (r-l)*arccos x := by
  let L := (r-x)/(r-l); let R := (x-l)/(r-l)
  have den := sub_pos.mpr lt
  have lp : 0≤L := div_nonneg (sub_nonneg.mpr h.2) den.le
  have rp : 0≤R := div_nonneg (sub_nonneg.mpr h.1) den.le
  have total : L+R=1 := by dsimp [L,R];field_simp;ring
  have mix : L*l+R*r=x := by dsimp [L,R];field_simp;ring
  have hmix := GeometryC11Angle.concave.2 (lt.le.trans top : l∈Set.Iic (1:ℝ)) (top : r∈Set.Iic (1:ℝ)) lp rp total
  simp only [smul_eq_mul,mix] at hmix
  have c := (add_le_add (mul_le_mul_of_nonneg_left hl lp) (mul_le_mul_of_nonneg_left hr rp)).trans
      (hmix.trans (GeometryC11Angle.below hx))
  dsimp [L,R] at c
  field_simp [den.ne'] at c
  linarith only [c]

/-- A chord of the concave lower envelope may be used on the entire box.
Only the upper bound of the cosine has to be tight. -/
theorem chord_comparison {u v w a b l r p μ : ℝ}
    (hu : Interval 0.2736 0.778 u) (hv : Interval 0.2736 0.778 v) (hw : Interval (-1) 0.778 w)
    (f : Feasible u v w) (mu : 0≤μ) (lt : l<r) (top : r≤1)
    (hl : a ≤ GeometryC11Angle.angle l) (hr : b ≤ GeometryC11Angle.angle r)
    (upper : angleUpper u v w ≤ r)
    (floor : 0≤p+μ*a)
    (chord : 0≤(r-l)*p + μ*(a*(r-angleUpper u v w)+b*(angleUpper u v w-l))) :
    0 ≤ p+μ*CaseGeometry.angle w u v := by
  let x := (w-u*v)/sqrt ((1-u^2)*(1-v^2))
  have hx := cos_domain hu hv f
  have pu : 0≤1-u^2 := by unfold Interval at hu;nlinarith [hu.1,hu.2]
  have xc : x≤angleUpper u v w := by
    dsimp [x];rw [Real.sqrt_mul pu];exact cosine_upper hu hv hw
  change 0≤p+μ*arccos x
  by_cases low : x≤l
  · have bound := (hl.trans (GeometryC11Angle.decreases (show x∈Set.Iic (1:ℝ) from hx.2) (lt.le.trans top) low)).trans
      (GeometryC11Angle.below hx)
    exact floor.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left bound mu))
  · have q := chord_lower hx lt top ⟨le_of_not_ge low,xc.trans upper⟩ hl hr
    have endpoint := mul_le_mul_of_nonneg_left q mu
    apply nonneg_of_mul_nonneg_right (a:=r-l) _ (sub_pos.mpr lt)
    by_cases order : b≤a
    · have m := mul_nonneg mu (mul_nonneg (sub_nonneg.mpr order) (sub_nonneg.mpr xc))
      dsimp only [x] at *
      linarith only [endpoint,chord,m]
    · have m := mul_nonneg mu (mul_nonneg (sub_nonneg.mpr (le_of_not_ge order)) (sub_nonneg.mpr (le_of_not_ge low)))
      have g := mul_nonneg (sub_pos.mpr lt).le floor
      dsimp only [x] at *
      linarith only [endpoint,g,m]
#print axioms chord_comparison
end
end T20.Spoke
