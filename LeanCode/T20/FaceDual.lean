import Mathlib.Tactic

namespace T20.FaceDual
open Finset
open scoped BigOperators

abbrev Corners := Fin 8
abbrev Rate := ℤ × ℤ

def improve (k r g : ℤ) (w : Rate) : Rate :=
  if r < 0 && g < k && w.1*(-r) < (k-g)*w.2 then (k-g,-r) else w

def propose (k : ℤ) (r g : Corners → ℤ) : Rate :=
  (List.finRange 8).foldl (fun w i => improve k (r i) (g i) w) (0,1)

def checkWith (k : ℤ) (r g : Corners → ℤ) (w : Rate) : Bool :=
  decide (0 ≤ w.1 ∧ 0 < w.2 ∧ ∀ i, w.1*r i ≤ w.2*(g i-k))

def check (k : ℤ) (r g : Corners → ℤ) : Bool := checkWith k r g (propose k r g)

private theorem average {r g w : Corners → ℝ} {k rate : ℝ} (hRate : 0 ≤ rate) (cuts : ∀ i, rate*r i ≤ g i-k)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i=1) (hr : 0 ≤ ∑ i, w i*r i) : k ≤ ∑ i, w i*g i := by
  have h : rate*(∑ i, w i*r i) ≤ (∑ i, w i*g i)-(∑ i,w i)*k := calc
    _ = ∑ i, w i*(rate*r i) := by rw [Finset.mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, w i*(g i-k) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cuts i) (hw i)
    _ = _ := by simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
  rw [hw₁,one_mul] at h
  linarith only [h,mul_nonneg hRate hr]

theorem checkWith_sound {k : ℤ} {r g : Corners → ℤ} {d : Rate} (hc : checkWith k r g d = true)
    (w : Corners → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i=1) (hr : 0 ≤ ∑ i, w i*(r i:ℝ)) :
    (k : ℝ) ≤ ∑ i, w i*(g i:ℝ) := by
  have h : 0 ≤ d.1 ∧ 0 < d.2 ∧ ∀ i, d.1*r i ≤ d.2*(g i-k) := of_decide_eq_true hc
  obtain ⟨hn,hd,hcut⟩ := h
  have hD : 0 < (d.2:ℝ) := by exact_mod_cast hd
  have hN : 0 ≤ (d.1:ℝ) := by exact_mod_cast hn
  refine average (rate := (d.1:ℝ)/(d.2:ℝ)) (div_nonneg hN hD.le) ?_ hw hw₁ hr
  intro i
  have edge : (d.1:ℝ)*(r i:ℝ) ≤ (d.2:ℝ)*((g i:ℝ)-(k:ℝ)) := by exact_mod_cast hcut i
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hD).2
  linarith only [edge]

theorem check_sound {k : ℤ} {r g : Corners → ℤ} (hc : check k r g = true) (w : Corners → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i=1) (hr : 0 ≤ ∑ i, w i*(r i:ℝ)) :
    (k : ℝ) ≤ ∑ i, w i*(g i:ℝ) := checkWith_sound hc w hw hw₁ hr

theorem pairs_sound {k : ℝ} {r g w : Corners → ℝ}
    (hc : ∀ i, 0 ≤ r i → k ≤ g i)
    (hp : ∀ i j, 0 ≤ r i → r j < 0 → g j < g i → k*(r i-r j) ≤ g i*(-r j)+g j*r i)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i,w i=1) (hr : 0 ≤ ∑ i,w i*r i) : k ≤ ∑ i,w i*g i := by
  classical
  let q (i : Corners) : ℝ := if r i < 0 ∧ g i < k then (k-g i)/(-r i) else 0
  have nonneg (i : Corners) : 0 ≤ q i := by
    by_cases h : r i < 0 ∧ g i < k
    · simpa only [q,if_pos h] using div_nonneg (sub_nonneg.mpr h.2.le) (neg_nonneg.mpr h.1.le)
    · simp [q,h]
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset Corners) q Finset.univ_nonempty
  refine average (rate := q j) (nonneg j) ?_ hw hw₁ hr
  intro i
  by_cases hi : 0 ≤ r i
  · have hg := hc i hi
    by_cases hj : r j < 0 ∧ g j < k
    · have hcross := hp i j hi hj.1 (hj.2.trans_le hg)
      rw [show q j = (k-g j)/(-r j) by simp [q,hj], div_mul_eq_mul_div]
      apply (div_le_iff₀ (neg_pos.mpr hj.1)).2
      nlinarith only [hcross]
    · rw [show q j = 0 by simp [q,hj],zero_mul]
      exact sub_nonneg.mpr hg
  · have hneg : r i < 0 := lt_of_not_ge hi
    by_cases hbad : g i < k
    · have hl := hm i (Finset.mem_univ i)
      rw [show q i = (k-g i)/(-r i) by simp [q,hneg,hbad]] at hl
      have h := (div_le_iff₀ (neg_pos.mpr hneg)).mp hl
      linarith only [h]
    · exact (mul_nonpos_of_nonneg_of_nonpos (nonneg j) hneg.le).trans (sub_nonneg.mpr (le_of_not_gt hbad))
#print axioms check_sound
#print axioms pairs_sound
end T20.FaceDual
