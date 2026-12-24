module

public import Mathlib.Analysis.Real.Pi.Bounds
public import CAP.Interval.SeriesSound
public import CAP.Interval.Boxes

/-!
# E6 and E11: constants, signs and chains of boxes, soundness

* `natB_sound`, `ratB_sound`, `piB_sound`: the three balls contain their numbers.
* `posB_sound`, `negB_sound`: a number in a ball above zero is positive, and one in a ball below zero is negative.
* `coverB_sound`: every position between `lo` and `hi` lies in a box of the list that passes the test.
* `fsin_sound`: `x * sinc x = sin x`, so that the sine needs no series of its own.
-/

@[expose] public section

namespace CAP.Interval

theorem natB_sound (p B n : ℕ) : FEnc p B (natB p B n) (n : ℝ) := by
  intro _
  show |(n : ℝ) * 2 ^ p - (((B + n <<< p : ℕ) : ℝ) - B)| ≤ ((0 : ℕ) : ℝ)
  rw [Nat.shiftLeft_eq]
  push_cast
  rw [show (n : ℝ) * 2 ^ p - ((B : ℝ) + n * 2 ^ p - B) = 0 by ring]
  simp

theorem ratB_sound (p B a d : ℕ) : FEnc p B (ratB p B a d) ((a : ℝ) / d) := by
  intro h
  have hd : 1 ≤ d := Nat.le_of_ble_eq_true h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have f := floor_div_bounds (a <<< p) d hd
  show |(a : ℝ) / d * 2 ^ p - (((B + (a <<< p) / d : ℕ) : ℝ) - B)| ≤ ((1 : ℕ) : ℝ)
  have e : (a : ℝ) / d * 2 ^ p = ((a <<< p : ℕ) : ℝ) / d := by
    rw [Nat.shiftLeft_eq]; push_cast; ring
  rw [e]
  push_cast
  have h1 : (((a <<< p) / d : ℕ) : ℝ) ≤ ((a <<< p : ℕ) : ℝ) / d := by rw [le_div_iff₀ hdR]; exact f.1
  have h2 : ((a <<< p : ℕ) : ℝ) / d < (((a <<< p) / d : ℕ) : ℝ) + 1 := by rw [div_lt_iff₀ hdR]; exact f.2
  rw [abs_le]
  constructor <;> linarith

theorem piB_sound (p B : ℕ) : FEnc p B (piB p B) Real.pi := by
  intro _
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hS : (0 : ℝ) < 2 ^ p := two_pow_pos' p
  have f := floor_div_bounds (628318530717958647693 <<< p) 200000000000000000000 (by norm_num)
  have g := floor_div_bounds (1 <<< p) 200000000000000000000 (by norm_num)
  show |Real.pi * 2 ^ p - (((B + (628318530717958647693 <<< p) / 200000000000000000000 : ℕ) : ℝ) - B)|
      ≤ (((1 <<< p) / 200000000000000000000 + 2 : ℕ) : ℝ)
  rw [Nat.shiftLeft_eq] at f
  rw [Nat.one_shiftLeft] at g
  rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
  push_cast at f g ⊢
  rw [abs_le]
  constructor <;> nlinarith [f.1, f.2, g.1, g.2, h1, h2, hS]

theorem hullB_sound (p B a d : ℕ) {v : ℝ} (h1 : (a : ℝ) / d ≤ v) (h2 : v ≤ ((a + 1 : ℕ) : ℝ) / d) :
    FEnc p B (hullB p B a d) v := by
  intro h
  have hd : 1 ≤ d := Nat.le_of_ble_eq_true h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hS : (0 : ℝ) < 2 ^ p := two_pow_pos' p
  have f := floor_div_bounds ((2 * a + 1) <<< p) (2 * d) (by omega)
  have g := floor_div_bounds (1 <<< p) (2 * d) (by omega)
  show |v * 2 ^ p - (((B + ((2 * a + 1) <<< p) / (2 * d) : ℕ) : ℝ) - B)| ≤ (((1 <<< p) / (2 * d) + 2 : ℕ) : ℝ)
  rw [Nat.shiftLeft_eq] at f
  rw [Nat.one_shiftLeft] at g
  rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
  rw [div_le_iff₀ hdR] at h1
  rw [le_div_iff₀ hdR] at h2
  push_cast at f g h2 ⊢
  have k1 : (a : ℝ) * 2 ^ p ≤ v * 2 ^ p * d := by nlinarith
  have k2 : v * 2 ^ p * d ≤ ((a : ℝ) + 1) * 2 ^ p := by nlinarith
  rw [abs_le]
  constructor
  · have : (v * 2 ^ p - (((2 * a + 1) * 2 ^ p / (2 * d) : ℕ) : ℝ) + (((2 ^ p / (2 * d) : ℕ) : ℝ) + 2)) * (2 * d) ≥ 0 := by
      nlinarith [f.1, f.2, g.1, g.2]
    nlinarith
  · have : ((((2 ^ p / (2 * d) : ℕ) : ℝ) + 2) - (v * 2 ^ p - (((2 * a + 1) * 2 ^ p / (2 * d) : ℕ) : ℝ))) * (2 * d) ≥ 0 := by
      nlinarith [f.1, f.2, g.1, g.2]
    nlinarith

theorem posB_sound {p B : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) (h : posB B x = true) : 0 < v := by
  have h' : (x.2.2 && Nat.blt (B + x.2.1) x.1) = true := h
  rw [Bool.and_eq_true, Nat.blt_eq] at h'
  have he := hx h'.1
  unfold Enc at he
  rw [abs_le] at he
  have h1 : ((B : ℝ) + x.2.1) < x.1 := by exact_mod_cast h'.2
  have h2 : 0 < v * 2 ^ p := by linarith [he.1]
  exact pos_of_mul_pos_left h2 (two_pow_pos' p).le

theorem negB_sound {p B : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) (h : negB B x = true) : v < 0 := by
  have h' : (x.2.2 && Nat.blt (x.1 + x.2.1) B) = true := h
  rw [Bool.and_eq_true, Nat.blt_eq] at h'
  have he := hx h'.1
  unfold Enc at he
  rw [abs_le] at he
  have h1 : ((x.1 : ℝ) + x.2.1) < B := by exact_mod_cast h'.2
  have h2 : v * 2 ^ p < 0 := by linarith [he.2]
  by_contra hc
  have := mul_nonneg (not_lt.mp hc) (two_pow_pos' p).le
  linarith

theorem chainB_cons (f : ℕ → ℕ → Bool) (x : ℕ × ℕ) (l : List (ℕ × ℕ)) (c : ℕ) :
    chainB f (x :: l) c = Bool.rec (motive := fun _ => ℕ) 0 (chainB f l (x.1 + x.2))
      (Nat.ble x.1 (c + x.2) && f x.1 x.2) := rfl

/-- A position behind `c` and up to the result of the chain lies in a box of the list. -/
theorem chainB_sound (f : ℕ → ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (c hi : ℕ), 0 < hi → hi ≤ chainB f l c →
    ∀ t : ℝ, (c : ℝ) < t → t ≤ hi → ∃ x ∈ l, f x.1 x.2 = true ∧ |t - x.1| ≤ x.2 := by
  intro l
  induction l with
  | nil =>
    intro c hi _ hle t h1 h2
    have e : chainB f [] c = c := rfl
    rw [e] at hle
    have : (hi : ℝ) ≤ c := by exact_mod_cast hle
    linarith
  | cons x l ih =>
    intro c hi hpos hle t h1 h2
    rw [chainB_cons] at hle
    cases hc : (Nat.ble x.1 (c + x.2) && f x.1 x.2) with
    | false =>
      rw [hc] at hle
      have hle' : hi ≤ 0 := hle
      omega
    | true =>
      rw [hc] at hle
      rw [Bool.and_eq_true, Nat.ble_eq] at hc
      by_cases ht : t ≤ ((x.1 + x.2 : ℕ) : ℝ)
      · refine ⟨x, List.mem_cons_self, hc.2, ?_⟩
        have h3 : (x.1 : ℝ) ≤ c + x.2 := by exact_mod_cast hc.1
        push_cast at ht
        rw [abs_le]
        constructor <;> linarith
      · obtain ⟨y, hy, hy2⟩ := ih (x.1 + x.2) hi hpos hle t (not_le.mp ht) h2
        exact ⟨y, List.mem_cons_of_mem _ hy, hy2⟩

/-- **Soundness of a cover by boxes.** -/
theorem coverB_sound {f : ℕ → ℕ → Bool} {l : List (ℕ × ℕ)} {lo hi : ℕ} (h : coverB f l lo hi = true)
    (t : ℝ) (h1 : (lo : ℝ) ≤ t) (h2 : t ≤ hi) : ∃ x ∈ l, f x.1 x.2 = true ∧ |t - x.1| ≤ x.2 := by
  have h' : (Nat.blt lo hi && Nat.ble hi (chainB f l lo)) = true := h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h'
  obtain ⟨hlt, hle⟩ := h'
  cases l with
  | nil =>
    have e : chainB f [] lo = lo := rfl
    rw [e] at hle
    omega
  | cons x l =>
    rw [chainB_cons] at hle
    cases hc : (Nat.ble x.1 (lo + x.2) && f x.1 x.2) with
    | false =>
      rw [hc] at hle
      have hle' : hi ≤ 0 := hle
      omega
    | true =>
      rw [hc] at hle
      rw [Bool.and_eq_true, Nat.ble_eq] at hc
      by_cases ht : t ≤ ((x.1 + x.2 : ℕ) : ℝ)
      · refine ⟨x, List.mem_cons_self, hc.2, ?_⟩
        have h3 : (x.1 : ℝ) ≤ lo + x.2 := by exact_mod_cast hc.1
        push_cast at ht
        rw [abs_le]
        constructor <;> linarith
      · obtain ⟨y, hy, hy2⟩ := chainB_sound f l (x.1 + x.2) hi (by omega) hle t (not_le.mp ht) h2
        exact ⟨y, List.mem_cons_of_mem _ hy, hy2⟩

/-- A position `t` in the box `(b, r)` is a number in the ball `(b, r)`. -/
theorem enc_of_box {p B b r : ℕ} {ρ : ℝ} (h : |(ρ * 2 ^ p + B) - b| ≤ r) : Enc p B b r ρ := by
  unfold Enc
  rw [show ρ * 2 ^ p - ((b : ℝ) - B) = (ρ * 2 ^ p + B) - b by ring]
  exact h

theorem mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx]; field_simp

/-- The sine of a ball: `sin x = x * sinc x`. -/
theorem fsin_sound {p B N : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) :
    FEnc p B (fmul p B x (fsinc p B N x)) (Real.sin v) := by
  rw [← mul_sinc]
  exact fmul_sound hx (fsinc_sound hx)

theorem fcosA_sound {p B T : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) :
    FEnc p B (fcosA p B T x) (Real.cos v) := fcos_sound hx

theorem fsincA_sound {p B T : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) :
    FEnc p B (fsincA p B T x) (Real.sinc v) := fsinc_sound hx

theorem fsinA_sound {p B T : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) :
    FEnc p B (fsinA p B T x) (Real.sin v) := fsin_sound hx

end CAP.Interval
