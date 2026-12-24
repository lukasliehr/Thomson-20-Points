import T20.GapOrdinary.Enclosure

noncomputable section
namespace T20.GapOrdinary.Enclose
open T20.Crossing (R)
open T20.Crossing.Code (horner horner_val)
open Gap

def point (u : ℝ) := (389 - 889*u)/500
def den (u : ℝ) := Rank.Zonal.eval u denom
def num (u : ℝ) := Rank.Zonal.eval u numer
def value (u : ℝ) := num u / den u
def error : ℝ := 1 / (scale:ℝ)

theorem error_pos : 0 < error := by norm_num [error,scale]

theorem den_pos {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : 0 < den u := by
  have := hu.1
  norm_num [den,denom,Rank.Zonal.eval]
  positivity

theorem range {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : point u ∈ Set.Icc (-1:ℝ) 0.778 := by
  unfold point
  constructor <;> linarith [hu.1,hu.2]

theorem power {a : ℝ} (ha : a ∈ Set.Icc (-1:ℝ) 0.778) :
    (2-2*a) * f a ^ 2 = 1 := by
  have h : 0 < 2-2*a := by linarith [ha.2]
  rw [f,inv_pow,Real.sq_sqrt h.le, mul_inv_cancel₀ h.ne']

theorem factor {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    (111+889*u)^3 * (s * (f (point u))^3)^2 = 250^3 * s^2 := by
  calc
    _ = 250^3 * s^2 * ((2-2*point u) * f (point u)^2)^3 := by unfold point; ring
    _ = _ := by rw [power (range hu)]; ring

theorem between {α p q d r : ℝ} (ha : 0 < α) (hp : 0 ≤ p)
    (hq : 0 < q) (hd : 0 < d) (hr : 0 ≤ r)
    (hl : α*(d*p-q)^2 ≤ α*(d*q*r)^2) (hh : α*(d*q*r)^2 ≤ α*(d*p+q)^2) :
    |p/q-r| ≤ 1/d := by
  have h1 : d*p-q ≤ d*q*r := by
    nlinarith [le_of_mul_le_mul_left hl ha,show 0 ≤ d*q*r by positivity]
  have h2 : d*q*r ≤ d*p+q := by
    nlinarith [le_of_mul_le_mul_left hh ha,show 0 ≤ d*p+q by positivity]
  rw [abs_le]
  constructor <;> field_simp <;> linarith

set_option maxHeartbeats 1200000 in
theorem accurate {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |value u - f (point u)^3| ≤ error := by
  have hh := upper_ok u hu
  have hl := lower_ok u hu
  have hp := pos_ok u hu
  simp only [upper, lower, pos, R.val_sub, R.val_add, R.val_pow, R.val_mul, R.val_nat,
    Nat.cast_ofNat, horner_val, R.val_var, Matrix.cons_val_zero, sub_nonneg] at hh hl hp
  apply between (α:=(111+889*u)^3) (by have := hu.1; positivity) hp (den_pos hu)
    (by norm_num [scale]) (by unfold f; positivity)
  · rw [factor hu]
    exact hl
  · rw [factor hu]
    exact hh
#print axioms accurate
end T20.GapOrdinary.Enclose
