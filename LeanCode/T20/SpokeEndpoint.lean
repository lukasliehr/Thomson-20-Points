import T20.SpokeAngleChord
import T20.NumericBall
import CAP.Interval.SeriesSound
namespace T20.Spoke
open Real Numeric
noncomputable section

def cosEndpoint (a : ℕ) : Value :=
  let v := Value.rat a (2^22)
  ⟨CAP.Interval.fcos precision offset 17 v.ball,cos v.real,CAP.Interval.fcos_sound v.sound⟩

def endpointOK (u : ℤ) (a : ℕ) : Bool :=
  if u≤0 then decide (10000000*((a:ℤ)*2^18+u) ≤ 15707963*2^40)
  else if a=0 then decide (u≤2^40)
  else decide (u≤2^40 ∧ a≤2*2^22) && (Value.rat u.toNat (2^40)).ltTest (cosEndpoint a)

theorem endpoint_sound {u : ℤ} {a : ℕ} (ok : endpointOK u a=true) :
    (a:ℝ)/2^22 ≤ GeometryC11Angle.angle ((u:ℝ)/2^40) := by
  unfold endpointOK at ok
  split at ok
  · rename_i hu
    have hu' : (u:ℝ)≤0 := by exact_mod_cast hu
    rw [GeometryC11Angle.negative (div_nonpos_of_nonpos_of_nonneg hu' (by positivity))]
    have test : (10000000:ℝ)*((a:ℝ)*2^18+u) ≤ 15707963*2^40 := by exact_mod_cast of_decide_eq_true ok
    linarith only [test,Real.pi_gt_d20]
  · rename_i hu
    have hu' : 0≤(u:ℝ) := by exact_mod_cast (le_of_not_ge hu)
    rw [GeometryC11Angle.positive (div_nonneg hu' (by positivity))]
    split at ok
    · rename_i e
      rw [e,Nat.cast_zero,zero_div];exact arccos_nonneg _
    obtain ⟨bounds,t⟩ := Bool.and_eq_true_iff.mp ok
    have top : (u:ℝ)≤2^40 := by exact_mod_cast (of_decide_eq_true bounds).1
    have lim : (a:ℝ)≤2*2^22 := by exact_mod_cast (of_decide_eq_true bounds).2
    have cmp : (u:ℝ)/2^40 < cos ((a:ℝ)/2^22) := by
      have val := Value.lt_of_test _ _ t
      have uv : (u.toNat:ℝ)=(u:ℝ) := by rw [←Int.cast_natCast,Int.toNat_of_nonneg (le_of_not_ge hu)]
      simpa only [cosEndpoint,Value.rat,uv,Nat.cast_pow,Nat.cast_ofNat] using val
    have valid := Real.cos_arccos (show -1≤(u:ℝ)/2^40 by linarith only [hu'])
      (show (u:ℝ)/2^40≤1 by linarith only [top])
    by_contra! gt
    have contra := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
      (show (a:ℝ)/2^22≤π by linarith only [lim,Real.pi_gt_three]) gt.le
    rw [valid] at contra
    exact cmp.not_ge contra
#print axioms endpoint_sound
end
end T20.Spoke
