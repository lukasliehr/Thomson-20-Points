module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import CAP.Interval.Ball
public import CAP.Interval.Series

/-!
# E6, interval arithmetic: entire functions by their power series, soundness

For `α, β ≥ 1` the function `serF α β` is the sum of the series with the terms
`(-1) ^ i * x ^ (2 * i) / ∏ j < i, (2 * j + α) * (2 * j + β)`.

* `ser_tail`: if `2 x ^ 2 ≤ (2 N + α) (2 N + β)`, the partial sum with `N` terms differs from the sum by at most
  twice the term `N`: from there on every term is at most half of the term before it.
* `horR_eq`, `serGo_inv`: Horner's rule with natural numbers yields the partial sum exactly.
* `serB_sound`, `fser_sound`: the ball of `serB` contains `F(x)`, for a function `F` with this series and with
  the Lipschitz constant `L`.
* `cos_eq_ser`, `sinc_eq_ser`: the series of the cosine and of `sinc`; `abs_sinc_sub_sinc_le`: `sinc` has the
  Lipschitz constant `1`, since `sinc x = ∫ t in 0..1, cos (t x)`. `fcos_sound`, `fsinc_sound`.
* `serH_sound`: the ball of `serH`, Horner's rule with balls, contains the sum of the series; it uses no property
  of the function beyond its series.
-/

@[expose] public section

namespace CAP.Interval

open Finset

/-! ## The series -/

theorem serK_pos {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (i : ℕ) : 0 < serK α β i := by
  show 0 < (2 * i + α) * (2 * i + β)
  exact Nat.mul_pos (by omega) (by omega)

theorem serK_mono (α β : ℕ) {i j : ℕ} (h : i ≤ j) : serK α β i ≤ serK α β j := by
  show (2 * i + α) * (2 * i + β) ≤ (2 * j + α) * (2 * j + β)
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The denominator of the term `i`. -/
noncomputable def serDen (α β i : ℕ) : ℝ := ∏ j ∈ range i, (serK α β j : ℝ)

theorem serDen_pos {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (i : ℕ) : 0 < serDen α β i :=
  prod_pos fun j _ => by exact_mod_cast serK_pos hα hβ j

theorem serDen_succ (α β i : ℕ) : serDen α β (i + 1) = serDen α β i * serK α β i := prod_range_succ _ _

/-- The term `i` of the series. -/
noncomputable def serTerm (α β : ℕ) (x : ℝ) (i : ℕ) : ℝ := (-1) ^ i * x ^ (2 * i) / serDen α β i

/-- The sum of the series. -/
noncomputable def serF (α β : ℕ) (x : ℝ) : ℝ := ∑' i, serTerm α β x i

theorem abs_serTerm {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (x : ℝ) (i : ℕ) :
    |serTerm α β x i| = x ^ (2 * i) / serDen α β i := by
  have h0 : (0 : ℝ) ≤ x ^ (2 * i) := by rw [pow_mul]; positivity
  unfold serTerm
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (serDen_pos hα hβ i),
    abs_of_nonneg h0]

theorem abs_serTerm_succ {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (x : ℝ) (i : ℕ) :
    |serTerm α β x (i + 1)| = |serTerm α β x i| * (x ^ 2 / serK α β i) := by
  rw [abs_serTerm hα hβ, abs_serTerm hα hβ, serDen_succ]
  have h1 : (0 : ℝ) < serDen α β i := serDen_pos hα hβ i
  have h2 : (0 : ℝ) < (serK α β i : ℝ) := by exact_mod_cast serK_pos hα hβ i
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
  field_simp

/-- A series whose terms from the index `N` on are bounded by `C 2 ^ (-j)` is summable, and its sum differs
from the partial sum with `N` terms by at most `2 C`. -/
theorem tail_geom {f : ℕ → ℝ} {N : ℕ} {C : ℝ} (h : ∀ j, |f (j + N)| ≤ C * (1 / 2) ^ j) :
    Summable f ∧ |∑' i, f i - ∑ i ∈ range N, f i| ≤ 2 * C := by
  have hg : Summable (fun j : ℕ => C * (1 / 2 : ℝ) ^ j) := summable_geometric_two.mul_left C
  have hs : Summable (fun j => f (j + N)) :=
    Summable.of_norm_bounded hg (fun j => by rw [Real.norm_eq_abs]; exact h j)
  have hf : Summable f := (summable_nat_add_iff N).mp hs
  refine ⟨hf, ?_⟩
  have e : ∑' i, f i - ∑ i ∈ range N, f i = ∑' j, f (j + N) := by
    rw [← hf.sum_add_tsum_nat_add N]; ring
  rw [e]
  have h1 : |∑' j, f (j + N)| ≤ ∑' j, |f (j + N)| := by
    have := norm_tsum_le_tsum_norm (f := fun j => f (j + N)) (by simpa [Real.norm_eq_abs] using hs.abs)
    simpa [Real.norm_eq_abs] using this
  have h2 : ∑' j, |f (j + N)| ≤ ∑' j, C * (1 / 2 : ℝ) ^ j := hs.abs.tsum_le_tsum h hg
  have h3 : ∑' j, C * (1 / 2 : ℝ) ^ j = 2 * C := by rw [tsum_mul_left, tsum_geometric_two]; ring
  linarith

theorem serTerm_decay {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {x : ℝ} {N : ℕ}
    (h : 2 * x ^ 2 ≤ (serK α β N : ℝ)) (j : ℕ) :
    |serTerm α β x (j + N)| ≤ |serTerm α β x N| * (1 / 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + N = (j + N) + 1 by ring, abs_serTerm_succ hα hβ, pow_succ]
    have hK : (serK α β N : ℝ) ≤ serK α β (j + N) := by exact_mod_cast serK_mono α β (Nat.le_add_left N j)
    have hpos : (0 : ℝ) < serK α β (j + N) := by exact_mod_cast serK_pos hα hβ (j + N)
    have hq : x ^ 2 / (serK α β (j + N) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos]; linarith
    calc |serTerm α β x (j + N)| * (x ^ 2 / serK α β (j + N))
        ≤ (|serTerm α β x N| * (1 / 2) ^ j) * (1 / 2) :=
          mul_le_mul ih hq (by positivity) (by positivity)
      _ = |serTerm α β x N| * ((1 / 2) ^ j * (1 / 2)) := by ring

/-- **The tail of the series.** -/
theorem ser_tail {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {x : ℝ} {N : ℕ} (h : 2 * x ^ 2 ≤ (serK α β N : ℝ)) :
    |serF α β x - ∑ i ∈ range N, serTerm α β x i| ≤ 2 * (x ^ (2 * N) / serDen α β N) := by
  have h1 := (tail_geom (f := serTerm α β x) (N := N) (C := |serTerm α β x N|) (serTerm_decay hα hβ h)).2
  rw [abs_serTerm hα hβ x N] at h1
  exact h1

/-! ## Horner's rule -/

/-- Horner's rule for the partial sum with `c + 1` terms of the series with the denominators `k 0, k 1, …` at a
point with the square `z`. -/
noncomputable def horR (z : ℝ) : (ℕ → ℝ) → ℕ → ℝ
  | _, 0 => 1
  | k, c + 1 => 1 - z / k 0 * horR z (fun j => k (j + 1)) c

theorem horR_eq (z : ℝ) : ∀ (c : ℕ) (k : ℕ → ℝ),
    horR z k c = ∑ i ∈ range (c + 1), (-1) ^ i * z ^ i / ∏ j ∈ range i, k j := by
  intro c
  induction c with
  | zero => intro k; simp [horR]
  | succ c ih =>
    intro k
    have h0 : ∑ i ∈ range (c + 1 + 1), (-1) ^ i * z ^ i / ∏ j ∈ range i, k j
        = ∑ i ∈ range (c + 1), (-1) ^ (i + 1) * z ^ (i + 1) / ∏ j ∈ range (i + 1), k j + 1 := by
      rw [sum_range_succ']; simp
    have hB : ∑ i ∈ range (c + 1), (-1) ^ (i + 1) * z ^ (i + 1) / ∏ j ∈ range (i + 1), k j
        = -(z / k 0 * ∑ i ∈ range (c + 1), (-1) ^ i * z ^ i / ∏ j ∈ range i, k (j + 1)) := by
      rw [mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [prod_range_succ', pow_succ, pow_succ]
      ring
    rw [h0, hB]
    show 1 - z / k 0 * horR z (fun j => k (j + 1)) c = _
    rw [ih]
    ring

theorem ser_partial_eq (α β : ℕ) (μ : ℝ) (N : ℕ) :
    horR (μ ^ 2) (fun j => (serK α β j : ℝ)) N = ∑ i ∈ range (N + 1), serTerm α β μ i := by
  rw [horR_eq]
  apply sum_congr rfl
  intro i _
  unfold serTerm serDen
  rw [← pow_mul]

theorem horner_step_real {s K D P Q y : ℝ} (hs : s ≠ 0) (hK : K ≠ 0) (hD : D ≠ 0) :
    (s * K * D + y * Q - y * P) / (s * K * D) = 1 - y / s / K * ((P - Q) / D) := by
  field_simp
  ring

theorem serGo_zero (s y α β off : ℕ) : serGo s y α β 0 off = (1, 0, 1) := rfl

theorem serGo_succ (s y α β c off : ℕ) : serGo s y α β (c + 1) off =
    (s * serK α β off * (serGo s y α β c (off + 1)).2.2 + y * (serGo s y α β c (off + 1)).2.1,
      y * (serGo s y α β c (off + 1)).1, s * serK α β off * (serGo s y α β c (off + 1)).2.2) := rfl

/-- The triple of `serGo` stands for the partial sum, and its third entry is the product of the denominators. -/
theorem serGo_inv {s y α β : ℕ} (hs : 0 < s) (hα : 1 ≤ α) (hβ : 1 ≤ β) : ∀ (c off : ℕ),
    0 < (serGo s y α β c off).2.2 ∧
    (((serGo s y α β c off).1 : ℝ) - (serGo s y α β c off).2.1) / (serGo s y α β c off).2.2
      = horR ((y : ℝ) / s) (fun j => (serK α β (off + j) : ℝ)) c ∧
    ((serGo s y α β c off).2.2 : ℝ) = (s : ℝ) ^ c * ∏ j ∈ range c, (serK α β (off + j) : ℝ) := by
  intro c
  induction c with
  | zero => intro off; rw [serGo_zero]; simp [horR]
  | succ c ih =>
    intro off
    obtain ⟨hD, hv, hd⟩ := ih (off + 1)
    rw [serGo_succ]
    have hK : 0 < serK α β off := serK_pos hα hβ off
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    have hKR : (0 : ℝ) < (serK α β off : ℝ) := by exact_mod_cast hK
    have hDR : (0 : ℝ) < ((serGo s y α β c (off + 1)).2.2 : ℝ) := by exact_mod_cast hD
    have e : (fun j => (serK α β (off + (j + 1)) : ℝ)) = fun j => (serK α β (off + 1 + j) : ℝ) := by
      funext j; rw [show off + (j + 1) = off + 1 + j by omega]
    refine ⟨Nat.mul_pos (Nat.mul_pos hs hK) hD, ?_, ?_⟩
    · show ((((s * serK α β off * (serGo s y α β c (off + 1)).2.2
            + y * (serGo s y α β c (off + 1)).2.1 : ℕ) : ℝ))
          - ((y * (serGo s y α β c (off + 1)).1 : ℕ) : ℝ))
            / ((s * serK α β off * (serGo s y α β c (off + 1)).2.2 : ℕ) : ℝ)
          = 1 - (y : ℝ) / s / (serK α β (off + 0) : ℝ)
            * horR ((y : ℝ) / s) (fun j => (serK α β (off + (j + 1)) : ℝ)) c
      rw [e, ← hv, Nat.add_zero]
      push_cast
      exact horner_step_real hsR.ne' hKR.ne' hDR.ne'
    · show (((s * serK α β off * (serGo s y α β c (off + 1)).2.2 : ℕ)) : ℝ) = _
      rw [prod_range_succ', pow_succ, e]
      push_cast
      rw [hd, Nat.add_zero]
      ring_nf

/-! ## The ball of a partial sum at the midpoint -/

theorem serB3_sound {p B α β L N r y s : ℕ} {g : ℕ × ℕ × ℕ} {F : ℝ → ℝ} {x μ : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hs : (s : ℝ) = (2 ^ p) ^ 2) (hy : (y : ℝ) / s = μ ^ 2)
    (hD : 0 < g.2.2) (hv : ((g.1 : ℝ) - g.2.1) / g.2.2 = ∑ i ∈ range (N + 1), serTerm α β μ i)
    (hd : (g.2.2 : ℝ) = (s : ℝ) ^ N * serDen α β N)
    (hF : ∀ t, F t = serF α β t) (hL : ∀ t u, |F t - F u| ≤ L * |t - u|)
    (hx : |x - μ| * 2 ^ p ≤ r) (hok : (serB3 p B α β L N r y s g).2.2 = true) :
    Enc p B (serB3 p B α β L N r y s g).1 (serB3 p B α β L N r y s g).2.1 (F x) := by
  have hS2 : (0 : ℝ) < 2 ^ p := two_pow_pos' p
  have hsR : (0 : ℝ) < s := by rw [hs]; positivity
  have hsN : 0 < s := by exact_mod_cast hsR
  have hok' : (Nat.ble ((g.2.1 <<< p) / g.2.2) (B + (g.1 <<< p) / g.2.2) &&
      Nat.ble (2 * y) (s * serK α β (N + 1))) = true := hok
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hok'
  obtain ⟨hle, htl⟩ := hok'
  have hDR : (0 : ℝ) < (g.2.2 : ℝ) := by exact_mod_cast hD
  have hKN : (0 : ℝ) < (serK α β N : ℝ) := by exact_mod_cast serK_pos hα hβ N
  have hden : (0 : ℝ) < serDen α β N := serDen_pos hα hβ N
  -- the tail at the midpoint
  have htl' : 2 * μ ^ 2 ≤ (serK α β (N + 1) : ℝ) := by
    have h1 : (2 : ℝ) * y ≤ s * serK α β (N + 1) := by exact_mod_cast htl
    rw [← hy, show 2 * ((y : ℝ) / s) = (2 * y) / s by ring, div_le_iff₀ hsR]
    linarith
  have htail := ser_tail hα hβ (x := μ) (N := N + 1) htl'
  have hT : 2 * (μ ^ (2 * (N + 1)) / serDen α β (N + 1)) * 2 ^ p
      = (((2 * y ^ (N + 1)) <<< p : ℕ) : ℝ) / ((g.2.2 * s * serK α β N : ℕ) : ℝ) := by
    rw [serDen_succ, Nat.shiftLeft_eq]
    push_cast
    rw [hd, pow_mul, ← hy, div_pow]
    field_simp
    ring
  have hdenN : 0 < g.2.2 * s * serK α β N := Nat.mul_pos (Nat.mul_pos hD hsN) (serK_pos hα hβ N)
  have hTlt := div_lt_floor_add_one ((2 * y ^ (N + 1)) <<< p) (g.2.2 * s * serK α β N) hdenN
  -- the two quotients of the midpoint
  have fP := floor_div_bounds (g.1 <<< p) g.2.2 hD
  have fQ := floor_div_bounds (g.2.1 <<< p) g.2.2 hD
  have hP1 : ((g.1 <<< p / g.2.2 : ℕ) : ℝ) ≤ ((g.1 <<< p : ℕ) : ℝ) / g.2.2 := by
    rw [le_div_iff₀ hDR]; exact fP.1
  have hP2 : ((g.1 <<< p : ℕ) : ℝ) / g.2.2 < ((g.1 <<< p / g.2.2 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hDR]; exact fP.2
  have hQ1 : ((g.2.1 <<< p / g.2.2 : ℕ) : ℝ) ≤ ((g.2.1 <<< p : ℕ) : ℝ) / g.2.2 := by
    rw [le_div_iff₀ hDR]; exact fQ.1
  have hQ2 : ((g.2.1 <<< p : ℕ) : ℝ) / g.2.2 < ((g.2.1 <<< p / g.2.2 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hDR]; exact fQ.2
  have hSval : (∑ i ∈ range (N + 1), serTerm α β μ i) * 2 ^ p
      = ((g.1 <<< p : ℕ) : ℝ) / g.2.2 - ((g.2.1 <<< p : ℕ) : ℝ) / g.2.2 := by
    rw [← hv, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    push_cast
    field_simp
  have a1 : |(F x - F μ) * 2 ^ p| ≤ (L : ℝ) * r := by
    rw [abs_mul, abs_of_pos hS2]
    calc |F x - F μ| * 2 ^ p ≤ ((L : ℝ) * |x - μ|) * 2 ^ p := mul_le_mul_of_nonneg_right (hL x μ) hS2.le
      _ = (L : ℝ) * (|x - μ| * 2 ^ p) := by ring
      _ ≤ (L : ℝ) * r := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg L)
  have a2 : |(F μ - ∑ i ∈ range (N + 1), serTerm α β μ i) * 2 ^ p|
      ≤ (((2 * y ^ (N + 1)) <<< p / (g.2.2 * s * serK α β N) : ℕ) : ℝ) + 1 := by
    rw [abs_mul, abs_of_pos hS2, hF μ]
    calc |serF α β μ - ∑ i ∈ range (N + 1), serTerm α β μ i| * 2 ^ p
        ≤ 2 * (μ ^ (2 * (N + 1)) / serDen α β (N + 1)) * 2 ^ p := mul_le_mul_of_nonneg_right htail hS2.le
      _ = (((2 * y ^ (N + 1)) <<< p : ℕ) : ℝ) / ((g.2.2 * s * serK α β N : ℕ) : ℝ) := hT
      _ ≤ (((2 * y ^ (N + 1)) <<< p / (g.2.2 * s * serK α β N) : ℕ) : ℝ) + 1 := hTlt.le
  show |F x * 2 ^ p - (((B + (g.1 <<< p) / g.2.2 - (g.2.1 <<< p) / g.2.2 : ℕ) : ℝ) - B)|
      ≤ ((L * r + ((2 * y ^ (N + 1)) <<< p) / (g.2.2 * s * serK α β N) + 3 : ℕ) : ℝ)
  rw [Nat.cast_sub hle]
  push_cast
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, hSval, hP1, hP2, hQ1, hQ2]

/-- **Soundness of the ball of a series.** -/
theorem serB_sound {p B α β L N b r : ℕ} {x : ℝ} {F : ℝ → ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hF : ∀ t, F t = serF α β t) (hL : ∀ t u, |F t - F u| ≤ L * |t - u|)
    (hx : Enc p B b r x) (hok : (serB p B α β L N b r).2.2 = true) :
    Enc p B (serB p B α β L N b r).1 (serB p B α β L N b r).2.1 (F x) := by
  have hS2 : (0 : ℝ) < 2 ^ p := two_pow_pos' p
  have hspos : 0 < 1 <<< (2 * p) := by rw [Nat.one_shiftLeft]; exact Nat.two_pow_pos _
  obtain ⟨hD, hv, hd⟩ := serGo_inv (s := 1 <<< (2 * p))
    (y := ((b - B) + (B - b)) * ((b - B) + (B - b))) hspos hα hβ N 0
  have hsR : ((1 <<< (2 * p) : ℕ) : ℝ) = (2 ^ p) ^ 2 := by
    rw [Nat.one_shiftLeft]; push_cast; rw [pow_mul']
  have ha : (((b - B) + (B - b) : ℕ) : ℝ) = |(b : ℝ) - B| := by rw [abs_cast_sub]; push_cast; ring
  have hyR : ((((b - B) + (B - b)) * ((b - B) + (B - b)) : ℕ) : ℝ) / ((1 <<< (2 * p) : ℕ) : ℝ)
      = (((b : ℝ) - B) / 2 ^ p) ^ 2 := by
    rw [hsR, Nat.cast_mul, ha, div_pow, ← sq, sq_abs]
  refine serB3_sound (y := ((b - B) + (B - b)) * ((b - B) + (B - b))) (s := 1 <<< (2 * p))
    (g := serGo (1 <<< (2 * p)) (((b - B) + (B - b)) * ((b - B) + (B - b))) α β N 0)
    (μ := ((b : ℝ) - B) / 2 ^ p) hα hβ hsR hyR hD ?_ ?_ hF hL ?_ hok
  · rw [hv, hyR]
    simp only [Nat.zero_add]
    exact ser_partial_eq α β _ N
  · rw [hd]
    simp only [Nat.zero_add]
    rfl
  · unfold Enc at hx
    have e : |x - ((b : ℝ) - B) / 2 ^ p| * 2 ^ p = |x * 2 ^ p - ((b : ℝ) - B)| := by
      rw [← abs_of_pos hS2, ← abs_mul, abs_of_pos hS2]
      congr 1
      field_simp
    rw [e]
    exact hx

theorem fser_sound {p B α β L N : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} {F : ℝ → ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hF : ∀ t, F t = serF α β t) (hL : ∀ t u, |F t - F u| ≤ L * |t - u|) (hx : FEnc p B x v) :
    FEnc p B (fser p B α β L N x) (F v) := by
  intro h
  obtain ⟨h1, h2⟩ := withFlag_ok h
  exact serB_sound hα hβ hF hL (hx h2) h1

/-! ## The cosine and `sinc` -/

theorem serDen_one_two (i : ℕ) : serDen 1 2 i = ((2 * i).factorial : ℝ) := by
  induction i with
  | zero => simp [serDen]
  | succ i ih =>
    rw [serDen_succ, ih, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    show ((2 * i).factorial : ℝ) * (((2 * i + 1) * (2 * i + 2) : ℕ) : ℝ) = _
    push_cast
    ring

theorem cos_eq_ser (x : ℝ) : Real.cos x = serF 1 2 x := by
  have h := Real.hasSum_cos x
  have e : (fun n : ℕ => (-1) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ)) = serTerm 1 2 x := by
    funext n
    unfold serTerm
    rw [serDen_one_two]
  rw [e] at h
  exact h.tsum_eq.symm

theorem serDen_two_three (i : ℕ) : serDen 2 3 i = ((2 * i + 1).factorial : ℝ) := by
  induction i with
  | zero => simp [serDen]
  | succ i ih =>
    rw [serDen_succ, ih, show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring,
      Nat.factorial_succ (2 * i + 1 + 1), Nat.factorial_succ (2 * i + 1)]
    show ((2 * i + 1).factorial : ℝ) * (((2 * i + 2) * (2 * i + 3) : ℕ) : ℝ) = _
    push_cast
    ring

theorem sinc_eq_ser (x : ℝ) : Real.sinc x = serF 2 3 x := by
  by_cases hx : x = 0
  · subst hx
    rw [Real.sinc_zero]
    symm
    show ∑' i, serTerm 2 3 0 i = 1
    rw [tsum_eq_single 0]
    · simp [serTerm, serDen]
    · intro i hi
      unfold serTerm
      rw [zero_pow (by omega), mul_zero, zero_div]
  · rw [Real.sinc_of_ne_zero hx]
    have h := (Real.hasSum_sin x).div_const x
    have e : (fun n : ℕ => (-1) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) / x) = serTerm 2 3 x := by
      funext n
      unfold serTerm
      rw [serDen_two_three, pow_succ]
      field_simp
    rw [e] at h
    exact h.tsum_eq.symm

theorem sinc_eq_integral (x : ℝ) : Real.sinc x = ∫ t in (0 : ℝ)..1, Real.cos (t * x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx, intervalIntegral.integral_comp_mul_right (fun t => Real.cos t) hx]
    simp [integral_cos, div_eq_inv_mul]

/-- `sinc` has the Lipschitz constant `1`. -/
theorem abs_sinc_sub_sinc_le (x y : ℝ) : |Real.sinc x - Real.sinc y| ≤ |x - y| := by
  have hc : ∀ z : ℝ, IntervalIntegrable (fun t => Real.cos (t * z)) MeasureTheory.volume 0 1 := fun z =>
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  rw [sinc_eq_integral, sinc_eq_integral, ← intervalIntegral.integral_sub (hc x) (hc y)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => Real.cos (t * x) - Real.cos (t * y)) (C := |x - y|) (by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]
      calc |Real.cos (t * x) - Real.cos (t * y)| ≤ |t * x - t * y| := Real.abs_cos_sub_cos_le _ _
        _ = |t| * |x - y| := by rw [← mul_sub, abs_mul]
        _ ≤ 1 * |x - y| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            rw [abs_of_pos ht.1]
            exact ht.2
        _ = |x - y| := one_mul _)
  simpa [Real.norm_eq_abs] using h

theorem fcos_sound {p B N : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) :
    FEnc p B (fcos p B N x) (Real.cos v) :=
  fser_sound (F := Real.cos) (by decide) (by decide) cos_eq_ser
    (fun t u => by rw [Nat.cast_one, one_mul]; exact Real.abs_cos_sub_cos_le t u) hx

theorem fsinc_sound {p B N : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hx : FEnc p B x v) :
    FEnc p B (fsinc p B N x) (Real.sinc v) :=
  fser_sound (F := Real.sinc) (by decide) (by decide) sinc_eq_ser
    (fun t u => by rw [Nat.cast_one, one_mul]; exact abs_sinc_sub_sinc_le t u) hx

/-! ## Horner's rule with balls -/

theorem divnB_sound {p B b r k : ℕ} {x : ℝ} (hx : Enc p B b r x) (hok : (divnB B b r k).2.2 = true) :
    Enc p B (divnB B b r k).1 (divnB B b r k).2.1 (x / k) := by
  have hok' : (Nat.ble 1 k && Nat.ble ((B - b) / k) (B + (b - B) / k)) = true := hok
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hok'
  obtain ⟨hk, hle⟩ := hok'
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have f1 := floor_div_bounds (b - B) k hk
  have f2 := floor_div_bounds (B - b) k hk
  have f3 := floor_div_bounds r k hk
  have e := cast_parts B b
  unfold Enc at hx
  rw [abs_le] at hx
  show |x / k * 2 ^ p - (((B + (b - B) / k - (B - b) / k : ℕ) : ℝ) - B)| ≤ ((r / k + 2 : ℕ) : ℝ)
  rw [Nat.cast_sub hle]
  have key : x / k * 2 ^ p - (((B + (b - B) / k : ℕ) : ℝ) - (((B - b) / k : ℕ) : ℝ) - B)
      = (x * 2 ^ p - ((((b - B) / k : ℕ) : ℝ) - (((B - b) / k : ℕ) : ℝ)) * k) / k := by
    push_cast
    field_simp
    ring
  rw [key, abs_le, le_div_iff₀ hkR, div_le_iff₀ hkR]
  push_cast
  constructor <;> nlinarith [f1.1, f1.2, f2.1, f2.2, f3.1, f3.2, hx.1, hx.2, e]

theorem fdivn_sound {p B k : ℕ} {x : ℕ × ℕ × Bool} {a : ℝ} (hx : FEnc p B x a) :
    FEnc p B (fdivn B x k) (a / k) := by
  intro h
  obtain ⟨h1, h2⟩ := withFlag_ok h
  exact divnB_sound (hx h2) h1

theorem serHGo_sound {p B α β : ℕ} {yb : ℕ × ℕ × Bool} {z : ℝ} (hy : FEnc p B yb z) : ∀ (c off : ℕ),
    FEnc p B (serHGo p B α β yb c off) (horR z (fun j => (serK α β (off + j) : ℝ)) c) := by
  intro c
  induction c with
  | zero => intro off; exact fenc_one p B
  | succ c ih =>
    intro off
    have e : (fun j => (serK α β (off + (j + 1)) : ℝ)) = fun j => (serK α β (off + 1 + j) : ℝ) := by
      funext j; rw [show off + (j + 1) = off + 1 + j by omega]
    have h := fsub_sound (fenc_one p B) (fdivn_sound (k := serK α β off) (fmul_sound hy (ih (off + 1))))
    have e2 : horR z (fun j => (serK α β (off + j) : ℝ)) (c + 1)
        = 1 - z * horR z (fun j => (serK α β (off + 1 + j) : ℝ)) c / (serK α β off : ℝ) := by
      show 1 - z / (serK α β (off + 0) : ℝ) * horR z (fun j => (serK α β (off + (j + 1)) : ℝ)) c = _
      rw [e, Nat.add_zero]
      ring
    rw [e2]
    exact h

theorem serH2_sound {p B α β N : ℕ} {x : ℕ × ℕ × Bool} {y s D X : ℕ} {v : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hs : (s : ℝ) = (2 ^ p) ^ 2) (hy : y = X * X) (hd : (D : ℝ) = (s : ℝ) ^ N * serDen α β N)
    (hX : x.2.2 = true → |v| * 2 ^ p ≤ X) (hx : FEnc p B x v) :
    FEnc p B (serH2 p B α β N x y s D) (serF α β v) := by
  intro h
  obtain ⟨h1, h2⟩ := withFlag_ok h
  rw [Bool.and_eq_true, Nat.ble_eq] at h2
  obtain ⟨hxf, htl⟩ := h2
  have hS2 : (0 : ℝ) < 2 ^ p := two_pow_pos' p
  have hsR : (0 : ℝ) < s := by rw [hs]; positivity
  have hsN : 0 < s := by exact_mod_cast hsR
  have hden : (0 : ℝ) < serDen α β N := serDen_pos hα hβ N
  have hKN : (0 : ℝ) < (serK α β N : ℝ) := by exact_mod_cast serK_pos hα hβ N
  have hDR : (0 : ℝ) < D := by rw [hd]; positivity
  have hDN : 0 < D := by exact_mod_cast hDR
  have hXv := hX hxf
  -- the square of the argument is at most `y / s`
  have hv2 : v ^ 2 ≤ (y : ℝ) / s := by
    rw [le_div_iff₀ hsR, hs, hy]
    push_cast
    have h0 : (0 : ℝ) ≤ |v| * 2 ^ p := by positivity
    have : (|v| * 2 ^ p) ^ 2 ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ h0 hXv 2
    calc v ^ 2 * (2 ^ p) ^ 2 = (|v| * 2 ^ p) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ (X : ℝ) ^ 2 := this
      _ = (X : ℝ) * X := sq _
  have htl' : 2 * v ^ 2 ≤ (serK α β (N + 1) : ℝ) := by
    have h3 : (2 : ℝ) * y ≤ s * serK α β (N + 1) := by exact_mod_cast htl
    have h4 : (y : ℝ) / s * s = y := div_mul_cancel₀ _ hsR.ne'
    have h5 : (2 : ℝ) * ((y : ℝ) / s) ≤ serK α β (N + 1) := by
      rw [show 2 * ((y : ℝ) / s) = (2 * y) / s by ring, div_le_iff₀ hsR]
      linarith
    linarith
  have htail := ser_tail hα hβ (x := v) (N := N + 1) htl'
  -- the tail in units of `2 ^ (-p)`
  have hpow : v ^ (2 * (N + 1)) ≤ ((y : ℝ) / s) ^ (N + 1) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg v) hv2 _
  have hT : 2 * (((y : ℝ) / s) ^ (N + 1) / serDen α β (N + 1)) * 2 ^ p
      = (((2 * y ^ (N + 1)) <<< p : ℕ) : ℝ) / ((D * s * serK α β N : ℕ) : ℝ) := by
    rw [serDen_succ, Nat.shiftLeft_eq]
    push_cast
    rw [hd, div_pow]
    field_simp
    ring
  have hdenN : 0 < D * s * serK α β N := Nat.mul_pos (Nat.mul_pos hDN hsN) (serK_pos hα hβ N)
  have hTlt := div_lt_floor_add_one ((2 * y ^ (N + 1)) <<< p) (D * s * serK α β N) hdenN
  have hden1 : (0 : ℝ) < serDen α β (N + 1) := serDen_pos hα hβ (N + 1)
  have hE : Enc p B B ((2 * y ^ (N + 1)) <<< p / (D * s * serK α β N) + 1)
      (serF α β v - ∑ i ∈ range (N + 1), serTerm α β v i) := by
    unfold Enc
    rw [sub_self, sub_zero, abs_mul, abs_of_pos hS2]
    push_cast
    calc |serF α β v - ∑ i ∈ range (N + 1), serTerm α β v i| * 2 ^ p
        ≤ 2 * (v ^ (2 * (N + 1)) / serDen α β (N + 1)) * 2 ^ p := mul_le_mul_of_nonneg_right htail hS2.le
      _ ≤ 2 * (((y : ℝ) / s) ^ (N + 1) / serDen α β (N + 1)) * 2 ^ p := by
          apply mul_le_mul_of_nonneg_right _ hS2.le
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact div_le_div_of_nonneg_right hpow hden1.le
      _ = (((2 * y ^ (N + 1)) <<< p : ℕ) : ℝ) / ((D * s * serK α β N : ℕ) : ℝ) := hT
      _ ≤ (((2 * y ^ (N + 1)) <<< p / (D * s * serK α β N) : ℕ) : ℝ) + 1 := hTlt.le
  have hsum := fadd_sound (serHGo_sound (α := α) (β := β) (fmul_sound hx hx) N 0) (FEnc.of_enc hE)
  have e : horR (v * v) (fun j => (serK α β (0 + j) : ℝ)) N
      + (serF α β v - ∑ i ∈ range (N + 1), serTerm α β v i) = serF α β v := by
    simp only [Nat.zero_add]
    rw [← sq, ser_partial_eq]
    ring
  rw [e] at hsum
  exact hsum h1

/-- **Soundness of Horner's rule with balls.** -/
theorem serH_sound {p B α β N : ℕ} {x : ℕ × ℕ × Bool} {v : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hx : FEnc p B x v) : FEnc p B (serH p B α β N x) (serF α β v) := by
  have hspos : 0 < 1 <<< (2 * p) := by rw [Nat.one_shiftLeft]; exact Nat.two_pow_pos _
  obtain ⟨_, _, hd⟩ := serGo_inv (s := 1 <<< (2 * p)) (y := 0) hspos hα hβ N 0
  have hsR : ((1 <<< (2 * p) : ℕ) : ℝ) = (2 ^ p) ^ 2 := by
    rw [Nat.one_shiftLeft]; push_cast; rw [pow_mul']
  refine serH2_sound (X := (x.1 - B) + (B - x.1) + x.2.1) hα hβ hsR rfl ?_ ?_ hx
  · simp only [Nat.zero_add] at hd
    exact hd
  · intro hf
    have hxe := hx hf
    unfold Enc at hxe
    have ha := abs_cast_sub B x.1
    have h1 : |v * 2 ^ p| ≤ |(x.1 : ℝ) - B| + x.2.1 := by
      calc |v * 2 ^ p| = |(v * 2 ^ p - ((x.1 : ℝ) - B)) + ((x.1 : ℝ) - B)| := by ring_nf
        _ ≤ |v * 2 ^ p - ((x.1 : ℝ) - B)| + |(x.1 : ℝ) - B| := abs_add_le' _ _
        _ ≤ |(x.1 : ℝ) - B| + x.2.1 := by linarith
    rw [abs_mul, abs_of_pos (two_pow_pos' p)] at h1
    push_cast
    linarith

end CAP.Interval
