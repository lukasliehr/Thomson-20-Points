import T20.CertRange
import T20.SphericalAngle
import T20.CubeInterpolation
namespace T20.AngleCurvature
open CertRange
noncomputable section
def invY (y : R) : R := ⟨0,1/(1-y.hi^2)⟩
def primaryBound (u v w r : R) := ((v.mul w).sub u).mul (r.pow 3)
def secondBound (u v w r : R) : R :=
  let d := invY v
  let a := ((((R.pt 2).mul v).mul w).sub (u.mul ((R.pt 1).add (v.pow 2))))
  let b := (w.sub (u.mul v)).mul (v.sub (u.mul w))
  ((a.mul (d.pow 2)).mul r).add ((b.mul d).mul (r.pow 3))

theorem invY_sound {v : R} {x : ℝ} (h : v.Holds x) (h0 : 0 ≤ v.lo) (h1 : v.hi < 1) :
    (invY v).Holds (1/(1-x^2)) := by
  have l : 0 ≤ x := (Rat.cast_nonneg.mpr h0).trans h.1
  have u : (v.hi:ℝ) < 1 := by exact_mod_cast h1
  have v0 : 0 ≤ (v.hi:ℝ) := l.trans h.2
  have vp : 0 < 1-(v.hi:ℝ)^2 := by nlinarith only [v0,u,mul_pos (sub_pos.mpr u) (by linarith only [v0] : 0<(1:ℝ)+v.hi)]
  have xle := pow_le_pow_left₀ l h.2 2
  have b : 1-(v.hi:ℝ)^2 ≤ 1-x^2 := by linarith only [xle]
  unfold R.Holds invY
  push_cast
  exact ⟨(one_div_pos.mpr (vp.trans_le b)).le,one_div_le_one_div_of_le vp b⟩

theorem primary_sound {u v w r : R} {x y z : ℝ} (hx : u.Holds x) (hy : v.Holds y)
    (hz : w.Holds z) (hr : r.Holds (Real.sqrt (SphericalAngle.det x y z))⁻¹) :
    (primaryBound u v w r).Holds ((y*z-x)/(Real.sqrt (SphericalAngle.det x y z))^3) := by
  simpa only [primaryBound,div_eq_mul_inv,inv_pow] using
    R.mul_sound (R.sub_sound (R.mul_sound hy hz) hx) (R.pow_sound hr 3)

theorem second_sound {u v w r : R} {x y z : ℝ} (hx : u.Holds x) (hy : v.Holds y)
    (hz : w.Holds z) (hr : r.Holds (Real.sqrt (SphericalAngle.det x y z))⁻¹)
    (h0 : 0 ≤ v.lo) (h1 : v.hi < 1) :
    (secondBound u v w r).Holds
      ((2*y*z-x*(1+y^2))/((1-y^2)^2*Real.sqrt (SphericalAngle.det x y z)) +
      (z-x*y)*(y-x*z)/((1-y^2)*(Real.sqrt (SphericalAngle.det x y z))^3)) := by
  have d := invY_sound hy h0 h1
  have a := R.sub_sound (R.mul_sound (R.mul_sound (R.pt_sound 2) hy) hz)
    (R.mul_sound hx (R.add_sound (R.pt_sound 1) (R.pow_sound hy 2)))
  have b := R.mul_sound (R.sub_sound hz (R.mul_sound hx hy)) (R.sub_sound hy (R.mul_sound hx hz))
  convert R.add_sound (R.mul_sound (R.mul_sound a (R.pow_sound d 2)) hr)
    (R.mul_sound (R.mul_sound b d) (R.pow_sound hr 3)) using 1
  push_cast
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,one_mul]
  <;> ring

theorem invRoot {r d : ℚ} {D : ℝ} (hd : 0<d) (hD : (d:ℝ) ≤ D)
    (hr : 0 ≤ r) (h : 1 ≤ d*r^2) : (R.mk 0 r).Holds (Real.sqrt D)⁻¹ := by
  have hdd : 0 < D := (Rat.cast_pos.mpr hd).trans_le hD
  have hs := Real.sqrt_pos.mpr hdd
  have r0 : (0:ℝ) ≤ r := Rat.cast_nonneg.mpr hr
  have cut : (1:ℝ) ≤ (d:ℝ)*(r:ℝ)^2 := by exact_mod_cast h
  have hle := mul_le_mul_of_nonneg_right hD (sq_nonneg (r:ℝ))
  have e : 1 ≤ (r:ℝ)*Real.sqrt D := by
    apply le_of_sq_le_sq _ (mul_nonneg r0 hs.le)
    rw [mul_pow,Real.sq_sqrt hdd.le]
    nlinarith only [cut,hle]
  constructor
  · simpa using (inv_pos.mpr hs).le
  · change (Real.sqrt D)⁻¹ ≤ (r:ℝ)
    rw [← one_div]
    exact (div_le_iff₀ hs).mpr e
#print axioms second_sound
end
end T20.AngleCurvature
