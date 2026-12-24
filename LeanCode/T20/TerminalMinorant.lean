import T20.MarkedPolynomial

namespace T20.TerminalMinorant
open Marked CAP.UniPos
noncomputable section

def compose : Coeffs → Coeffs → Coeffs
  | [],_ => []
  | a::as,p => if as.isEmpty then [a] else plus [a] (times p (compose as p))

theorem ev_compose (a p : Coeffs) (v : ℝ) : ev v (compose a p) = ev (ev v p) a := by
  induction a with
  | nil => simp [compose,ev]
  | cons a as ih =>
    rw [compose]
    by_cases h : as.isEmpty = true
    · have ha : as = [] := List.isEmpty_iff.mp h
      simp [ha,ev]
    · simp only [if_neg h,ev_plus,ev_times,ih,ev]; ring


structure Row where
  lo : ℚ
  hi : ℚ
  start : ℚ
  stop : ℚ
  loss : ℚ
  K : Coeffs
  deriving Inhabited

def radial (r : Row) : Coeffs := [r.start,r.stop-r.start]
def axis (r : Row) : Coeffs :=
  scale (1/(r.hi-r.lo)) (plus [2-r.lo-r.hi] (scale (-1) (times (radial r) (radial r))))
def remainder (r : Row) : Coeffs :=
  plus [1] (times (radial r) (plus [r.loss] (scale (-1) (compose r.K (axis r)))))

def price (r : Row) (t : ℝ) := ev ((2*t-(r.lo:ℝ)-r.hi)/((r.hi:ℝ)-r.lo)) r.K

theorem ev_remainder (r : Row) (v : ℝ) :
    ev v (remainder r) = 1 + ev v (radial r)*(r.loss-price r (1-(ev v (radial r))^2/2)) := by
  have ax : ev v (axis r) = (2*(1-(ev v (radial r))^2/2)-(r.lo:ℝ)-r.hi)/((r.hi:ℝ)-r.lo) := by
    simp [axis,ev_scale,ev_times,ev_plus,ev,div_eq_mul_inv]; ring
  simp [remainder,price,ev_plus,ev_times,ev_compose,ev_scale,ev,ax,sub_eq_add_neg]

def OK (r : Row) (c : PosCert) : Prop :=
  0 < r.start ∧ r.start < r.stop ∧ r.start^2 ≤ 2-2*r.hi ∧ 2-2*r.lo ≤ r.stop^2 ∧
  0 < c.den ∧ c.first=0 ∧ c.params.off=0 ∧ lastCut c.first c.cuts=2^c.params.s ∧
  checkPoly c.params c.packed c.first c.cuts=true ∧ rowPoly c = scale c.den (remainder r)
instance (r : Row) (c : PosCert) : Decidable (OK r c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem pair_lower (r : Row) (c : PosCert) (ok : OK r c) (t : ℝ)
    (ht : t ∈ Set.Icc (r.lo:ℝ) (r.hi:ℝ)) : price r t - r.loss ≤ (Real.sqrt (2-2*t))⁻¹ := by
  obtain ⟨ha,hb,hc,hd,den,first,off,last,test,poly⟩ := ok
  let s := Real.sqrt (2-2*t)
  have a : 0 < (r.start:ℝ) := by exact_mod_cast ha
  have b : (r.start:ℝ) < (r.stop:ℝ) := by exact_mod_cast hb
  have l : (r.start:ℝ)^2 ≤ 2-2*(r.hi:ℝ) := by exact_mod_cast hc
  have u : 2-2*(r.lo:ℝ) ≤ (r.stop:ℝ)^2 := by exact_mod_cast hd
  have sq : s^2 = 2-2*t := Real.sq_sqrt (by nlinarith only [l,ht.2,sq_nonneg (r.start:ℝ)])
  have sl : (r.start:ℝ) ≤ s := by nlinarith only [sq,l,ht.2,Real.sqrt_nonneg (2-2*t),a]
  have su : s ≤ (r.stop:ℝ) := by nlinarith only [sq,u,ht.1,Real.sqrt_nonneg (2-2*t),a,b]
  let v := (s-r.start)/((r.stop:ℝ)-r.start)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr sl) (sub_nonneg.mpr b.le)
  have hv' : v ≤ 1 := (div_le_one (sub_pos.mpr b)).mpr (by linarith only [su])
  have evs : ev v (radial r) = s := by simp [v,radial,ev]; field_simp [ne_of_gt (sub_pos.mpr b)]; ring
  have sig := (checkPoly_sound _ _ _ _ test v (by simpa [first,off] using hv)
    (by simpa [last,off] using hv')).1
  rw [← ev_row c v,poly,ev_scale] at sig
  have hn := nonneg_of_mul_nonneg_right sig (by exact_mod_cast den)
  rw [ev_remainder,evs,show 1-s^2/2=t by linarith only [sq]] at hn
  change _ ≤ s⁻¹
  rw [← one_div,le_div_iff₀ (a.trans_le sl)]
  linarith only [hn]
end
end T20.TerminalMinorant
