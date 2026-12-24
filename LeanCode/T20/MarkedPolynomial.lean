import CAP.UniPos.PolySound
import Mathlib.Tactic

namespace T20.Marked
open Finset CAP.UniPos
abbrev Coeffs := List ℚ

/-- Coefficients in ascending order. -/
noncomputable def ev (s : ℝ) : Coeffs → ℝ
  | [] => 0
  | a :: as => (a:ℝ) + s*ev s as

def plus : Coeffs → Coeffs → Coeffs
  | [], bs => bs
  | as, [] => as
  | a::as,b::bs => (a+b) :: plus as bs

def scale (a : ℚ) (p : Coeffs) := p.map (a * ·)
def times : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::as, b => plus (scale a b) (0::times as b)

theorem ev_plus (s : ℝ) (a b : Coeffs) : ev s (plus a b) = ev s a + ev s b := by
  induction a generalizing b with
  | nil => simp [ev,plus]
  | cons x xs ih => cases b <;> simp [plus,ev,ih,Rat.cast_add] <;> ring

theorem ev_scale (s : ℝ) (c : ℚ) (a : Coeffs) : ev s (scale c a) = (c:ℝ)*ev s a := by
  induction a with
  | nil => simp [ev,scale]
  | cons x xs ih => simp only [scale,List.map_cons,ev,Rat.cast_mul]; change _ + s*ev s (scale c xs) = _; rw [ih]; ring

theorem ev_times (s : ℝ) (a b : Coeffs) : ev s (times a b) = ev s a * ev s b := by
  induction a with
  | nil => simp [times,ev]
  | cons x xs ih => simp [times,ev_plus,ev_scale,ev,ih]; ring

/-- Each certificate column stores coefficients of T₀ through T₆ or T₅, divided by 2⁴³. -/
def expandCheb (x : Coeffs) : List Int → Coeffs → Coeffs → Coeffs
  | [],_,_ => []
  | c::cs,u,v => plus (scale ((c:ℚ)/2^43) u)
      (expandCheb x cs v (plus (times (scale 2 x) v) (scale (-1) u)))

def squares (x : Coeffs) : List (List Int) → Coeffs
  | [] => []
  | c :: cs =>
    let p := expandCheb x c [1] x
    plus (times p p) (squares x cs)

theorem squares_nonneg (x : Coeffs) (cols : List (List Int)) (s : ℝ) : 0 ≤ ev s (squares x cols) := by
  induction cols with
  | nil => simp [squares,ev]
  | cons c cs ih => exact (ev_plus ..).symm ▸ add_nonneg (by rw [ev_times]; exact mul_self_nonneg _) ih

structure Mark where
  lo : ℚ
  hi : ℚ
  count : ℕ
  base : ℚ
  plain : List (List Int)
  weighted : List (List Int)

/-- Full-box normalized coordinate as a polynomial in 1,000 times the physical product. -/
def Mark.axis (m : Mark) : Coeffs := [-(m.lo+m.hi)/(m.hi-m.lo), 2/(1000*(m.hi-m.lo))]
def Mark.price (m : Mark) : Coeffs :=
  let x := m.axis
  scale (1/(m.count:ℚ)) (plus (squares x m.plain)
    (times (plus [1] (scale (-1) (times x x))) (squares x m.weighted)))

theorem price_nonneg (m : Mark) (s : ℝ) (hx : |ev s m.axis| ≤ 1) : 0 ≤ ev s m.price := by
  simp only [Mark.price,ev_scale,ev_times,ev_plus,ev,Rat.cast_neg,Rat.cast_one,Rat.cast_div,
    Rat.cast_natCast,mul_zero,add_zero,neg_one_mul]
  exact mul_nonneg (by positivity) (add_nonneg (squares_nonneg ..)
    (mul_nonneg (by nlinarith only [(sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hx, sq_abs (ev s m.axis)]) (squares_nonneg ..)))

def ceiling : ℚ := 150881568334/1000000000
def gain (m : Mark) (k : Nat) : Coeffs := plus [m.base-ceiling] (scale k m.price)

structure PosCert where
  params : PParams
  packed : Nat
  first : Nat
  cuts : List Nat
  den : Nat

def rowPoly (c : PosCert) : Coeffs := (List.range (c.params.n+1)).map fun k => (coefZG c.params c.packed k : ℚ)

private theorem list_ev_sum (p : Coeffs) (s : ℝ) :
    ev s p = ∑ j ∈ range p.length, ((p[j]?.getD 0 : ℚ):ℝ) * s^j := by
  induction p with
  | nil => simp [ev]
  | cons a as ih => simp [ev,Finset.sum_range_succ',ih,pow_succ,Finset.mul_sum]; rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

theorem ev_row (c : PosCert) (s : ℝ) : ev s (rowPoly c) = pEvalG c.params c.packed s := by
  rw [list_ev_sum]
  simp only [rowPoly,List.length_map,List.length_range,pEvalG]
  apply sum_congr rfl
  intro j hj
  simp [mem_range.mp hj]

/-- A sign witness certifies every value up to the displayed order-statistic threshold. -/
theorem gain_pos (m : Mark) (k : ℕ) (c : PosCert) (s : ℝ)
    (ok : checkPoly c.params c.packed c.first c.cuts = true) (strict : c.params.st = 1)
    (hd : 0 < c.den) (poly : rowPoly c = scale c.den (gain m k))
    (lo : ((c.first:ℝ)-c.params.off)/2^c.params.s ≤ s)
    (hi : s ≤ ((lastCut c.first c.cuts:ℕ)- (c.params.off:ℝ))/2^c.params.s) :
    (ceiling:ℝ) < (m.base:ℝ) + k * ev s m.price := by
  have hp := (checkPoly_sound _ _ _ _ ok s lo hi).2 strict
  rw [← ev_row c s,poly,ev_scale] at hp
  have h := pos_of_mul_pos_right hp (by positivity)
  simp [gain,ev_plus,ev_scale,ev] at h
  linarith only [h]
end T20.Marked
