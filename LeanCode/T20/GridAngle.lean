import T20.NumericBall
import CAP.Interval.SeriesSound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace T20.GridAngle
noncomputable section
open T20.Numeric
def S : ℕ := 2^24
def segmentEnd : ℕ → ℕ
  | 0 => 273608 | 1 => 425000 | 2 => 560000 | 3 => 675000 | _ => 778000
/-- n=4*m bins in four linear pieces. k=4*m is the last endpoint. -/
def knotNum (m k : ℕ) := m*segmentEnd (k/m) + (k%m)*(segmentEnd (k/m+1)-segmentEnd (k/m))
def vk (m k : ℕ) := Value.rat (knotNum m k) (1000000*m)
def knot (m k : ℕ) := (vk m k).real
private def complement (x : Value) := (Value.nat 1).sub (x.mul x)
private def angleCos (m i j k : ℕ) :=
  let x:=vk m i; let y:=vk m j; let z:=vk m k
  (x.sub (y.mul z)).mul (((complement y).mul (complement z)).sqrt.inv)
def physical (m i j k : ℕ) := (knot m i-knot m j*knot m k)/Real.sqrt ((1-(knot m j)^2)*(1-(knot m k)^2))
private theorem angleCos_real (m i j k : ℕ) : (angleCos m i j k).real = physical m i j k := by
  simp only [angleCos,physical,knot,complement,Value.sub,Value.mul,Value.sqrt,Value.inv,Value.nat,div_eq_mul_inv,sq,Nat.cast_one]
private def cosBall (x : Value) : Value :=
  ⟨CAP.Interval.fcos precision offset 16 x.ball,Real.cos x.real,CAP.Interval.fcos_sound x.sound⟩
def verified (m i j k n : ℕ) : Bool :=
  let c := angleCos m i j k
  decide (n+1<3*S) && c.ltTest (cosBall (Value.rat n S)) && (cosBall (Value.rat (n+1) S)).ltTest c

theorem sound {m i j k n : ℕ} (h : verified m i j k n = true) :
    (n:ℝ)/S < Real.arccos (physical m i j k) ∧ Real.arccos (physical m i j k) < ((n:ℝ)+1)/S := by
  simp only [verified,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨hn,cl⟩,cr⟩ := h
  let x := physical m i j k
  let lo : ℝ := n/(S:ℝ)
  let hi : ℝ := ((n:ℝ)+1)/(S:ℝ)
  have hcl : x < Real.cos lo := by simpa only [x,lo,angleCos_real,cosBall,Value.rat] using Value.lt_of_test _ _ cl
  have hcr : Real.cos hi < x := by simpa only [x,hi,angleCos_real,cosBall,Value.rat,Nat.cast_add,Nat.cast_one] using Value.lt_of_test _ _ cr
  have hr : (n:ℝ)+1 < 3*(S:ℝ) := by exact_mod_cast hn
  have hiπ : hi ≤ Real.pi := le_trans (by dsimp [hi]; apply (div_le_iff₀ (by norm_num [S] : (0:ℝ)<S)).mpr; linarith only [hr]) Real.pi_gt_three.le
  have order : lo ≤ hi := by dsimp [lo,hi]; apply div_le_div_of_nonneg_right <;> first | positivity | linarith
  have range := Real.cos_arccos ((Real.neg_one_le_cos hi).trans hcr.le) (hcl.le.trans (Real.cos_le_one lo))
  change lo < Real.arccos x ∧ Real.arccos x < hi
  constructor
  · by_contra! hh
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg x) (order.trans hiπ) hh
    rw [range] at h; exact h.not_gt hcl
  · by_contra! hh
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (show 0≤hi by dsimp [hi]; positivity) (Real.arccos_le_pi x) hh
    rw [range] at h; exact h.not_gt hcr

theorem period : (6746518852:ℝ) < Real.pi*2^31 ∧ Real.pi*2^31 < 6746518853 := by
  constructor <;> nlinarith only [Real.pi_gt_d20,Real.pi_lt_d20]
#print axioms sound
end
end T20.GridAngle
