import T20.GeometryDistanceAngles
import T20.HullLongSector
namespace T20.GeometryDistance
open Real GeometrySupportAngle InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section

theorem floor_sqrt {q : ℚ} (hq : 0 ≤ q) : (root q : ℝ) ≤ √(q:ℝ) :=
  Real.le_sqrt_of_sq_le (by exact_mod_cast (root_enclosure hq).2.1)

private theorem deficit {x : ℝ} (h : |x|<1) : 0 < 1-x^2 := by
  nlinarith only [sq_abs x,mul_self_lt_mul_self (abs_nonneg _) h]

/-- Rounding the numerator outward works even when the measured cosine is negative. -/
theorem target_cos {T m z : ℚ} (tl : -1<T) (tm : T<m) (mn : m<0)
    (zg : 0≤z) (zl : z<1) (d : 0<m-T*z) (ap : 0<a T m z)
    {t u q : ℝ} (lo : (T:ℝ)≤t) (hi : t≤(m:ℝ)) (up : 0≤u) (uz : u≤(z:ℝ)) (target : q≤(m:ℝ)) :
    (q-t*u)/(√(1-u^2)*√(1-t^2)) ≤ (a T m z:ℝ) := by
  let v := (1-z^2)*(1-T^2)
  have hn : t<0 := hi.trans_lt (by exact_mod_cast mn)
  have tn : -1<t := lt_of_lt_of_le (by exact_mod_cast tl) lo
  have hp := deficit (show |t|<1 from abs_lt.mpr ⟨tn,by linarith only [hn]⟩)
  have ul : u<1 := uz.trans_lt (by exact_mod_cast zl)
  have hu := deficit (show |u|<1 by rwa [abs_of_nonneg up])
  have z1 : 0≤1-z^2 := by nlinarith only [mul_self_lt_mul_self zg zl]
  have T1 : 0≤1-T^2 := by nlinarith only [mul_pos (sub_pos.mpr (tm.trans mn |>.trans (by norm_num : (0:ℚ)<1))) (show 0<1+T by linarith)]
  have ve : root v ≠ 0 := by
    dsimp only [a] at ap
    rw [if_pos d.le] at ap
    intro e
    change 0 < (m-T*z)/root v at ap
    rw [e,div_zero] at ap
    exact lt_irrefl _ ap
  have av : (a T m z:ℝ)*(root v:ℝ)=(m:ℝ)-(T:ℝ)*z := by
    exact_mod_cast (show a T m z * root v=m-T*z by dsimp only [a]; rw [if_pos d.le]; exact div_mul_cancel₀ _ ve)
  have below : (root v:ℝ) ≤ √(1-u^2)*√(1-t^2) := by
    rw [←Real.sqrt_mul hu.le]
    apply (floor_sqrt (mul_nonneg z1 T1)).trans
    apply Real.sqrt_le_sqrt
    push_cast
    apply mul_le_mul _ _ (by exact_mod_cast T1) hu.le
    · nlinarith only [mul_self_le_mul_self up uz]
    · nlinarith only [mul_self_le_mul_self (neg_nonneg.mpr hn.le) (neg_le_neg lo)]
  apply (div_le_iff₀ (mul_pos (sqrt_pos.mpr hu) (sqrt_pos.mpr hp))).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left below (by exact_mod_cast ap.le : (0:ℝ)≤a T m z))
  rw [av]
  exact sub_le_sub target ((mul_le_mul_of_nonneg_right lo (by exact_mod_cast zg : (0:ℝ)≤z)).trans
    (mul_le_mul_of_nonpos_left uz hn.le))

theorem support_cos {z : ℚ} (zg : 0.752≤z) (zl : z<1)
    {s u : ℝ} (sh : 0.805≤s) (sl : s<1) (up : 0≤u) (uz : u≤(z:ℝ)) :
    (c z:ℝ) ≤ (s-u*s)/(√(1-u^2)*√(1-s^2)) := by
  have zz : (0.752:ℝ) ≤ z := by
    have r := (Rat.cast_le (K:=ℝ)).mpr zg
    norm_num at r ⊢; exact r
  have ul : u < 1 := uz.trans_lt (by exact_mod_cast zl)
  have sp : 0 ≤ s := by linarith only [sh]
  have hu := deficit (show |u|<1 by rwa [abs_of_nonneg up])
  have hs := deficit (show |s|<1 by rwa [abs_of_nonneg sp])
  have den : 0<√(1-u^2)*√(1-s^2) := by positivity
  let q := (0.805:ℚ)^2*(1-z)/((1-0.805^2)*(1+z))
  have qp : 0 ≤ q := by
    unfold q
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr zl.le))
      (mul_nonneg (by norm_num) (by linarith))
  dsimp only [c]; rw [if_neg (by nlinarith only [zg] : ¬z≤(0.805:ℚ)^2)]
  apply (floor_sqrt qp).trans
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg (by nlinarith only [mul_nonneg (sub_nonneg.mpr ul.le) sp]) den.le,?_⟩
  rw [div_pow,mul_pow,sq_sqrt hu.le,sq_sqrt hs.le]
  have zp : 0 < 1+(z:ℝ) := by linarith only [zz]
  have dp : 0 < 1+u := by positivity
  have e : (s-u*s)^2/((1-u^2)*(1-s^2))=s^2/(1-s^2)*((1-u)/(1+u)) := by
    field_simp
    <;> ring
  rw [e]
  dsimp [q]
  push_cast
  rw [mul_div_mul_comm]
  apply mul_le_mul _ _ (div_nonneg (sub_nonneg.mpr (by exact_mod_cast zl.le : (z:ℝ)≤1)) zp.le) (div_nonneg (sq_nonneg _) hs.le)
  · rw [div_le_div_iff₀ (by norm_num) hs]
    nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤0.805) sh]
  · rw [div_le_div_iff₀ zp dp]
    linarith only [uz]
#print axioms target_cos
#print axioms support_cos
end
end T20.GeometryDistance
