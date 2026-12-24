import CAP.Wsos.Cheb
import T20.GeometryValSort
import T20.GeometryValForce

/-! Charged two-point, root-square and signed force contributions. -/
noncomputable section
namespace T20.Valence
open T20.Separation
open T20.Inner Rank Finset

theorem scaled_bound (p : dirList) {x : ℝ} (hx : |x| ≤ 1) :
    |scaled p x| ≤ norm1 p := by
  simp only [scaled, Curves.seriesR, norm1, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2^48)]
  rw [← sum_div]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (CAP.Wsos.abs_tV_le hx _))) (by positivity)

theorem arg_abs {t : ℝ} (h : t ∈ Set.Icc (-1:ℝ) 0.778) : |arg t| ≤ 1 := by
  rw [arg, abs_le]
  constructor <;> linarith [h.1,h.2]

theorem estimate {r s t u M η : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ M) (he : |u-t| ≤ η) :
    s*(t*r) ≤ r*s*u + η*M := by
  have hmul := mul_le_mul (abs_sub_comm t u |>.trans_le he) hs (abs_nonneg _) ((abs_nonneg _).trans he)
  have h : |(t-u)*s*r| ≤ η*M := by
    simpa only [abs_mul, mul_one] using mul_le_mul hmul hr (abs_nonneg _) ((mul_nonneg
      ((abs_nonneg _).trans he) ((abs_nonneg _).trans hs)))
  linarith only [(abs_le.mp h).2]

theorem mixed_abs {Y : Config} (ha : admissible Y) (i j k : I) :
    |gram Y j k-gram Y i j*gram Y i k|≤1 := by
  have h := Bern.gram_det ha i j k
  have diag (i j : I) : (gram Y i j)^2≤1 := by
    have e := inner_sq_le (Y i) (Y j)
    simpa only [gram,ha.2,one_pow,mul_one] using e
  have hbound := mul_nonneg (sub_nonneg.mpr (diag i j)) (sq_nonneg (gram Y i k))
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  unfold Bern.det at h
  nlinarith only [h,hbound,sq_nonneg (gram Y i j)]

theorem rootlen {Y : Config} (ha : admissible Y) (i j : I) :
    Real.sqrt (2 - 2 * gram Y i j) = ‖Y i - Y j‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (Y i - Y j)), norm_sub_sq_real, ha.2, ha.2]
  exact congrArg Real.sqrt (by unfold gram; ring)

namespace Data
variable (D : Data) (Y : Config)

def classes (i : I) := kind D.d i

def roots : Roots where
  count := 11
  rank := 12
  amp := fun i m r j =>
    if i = j then 0 else D.amp (D.classes i) (D.classes j) m r (gram Y i j)

def weights (i j : I) := -D.weight (D.classes i) (D.classes j) (gram Y i j)
def corrected := (D.roots Y).S Y - mixedForce Y (D.weights Y)
def zpair (i j : I) := D.zone (D.classes i) (D.classes j) (gram Y i j)

def base (i j : I) := D.basic (D.classes i) (D.classes j) (gram Y i j)
def distributed (i j k : I) :=
  D.share (D.classes i) (D.classes j) (D.classes k) (gram Y i j)

def bound (i j k : I) := D.constant (D.classes i) (D.classes j) (D.classes k)

theorem zero : rootConst (D.corrected Y) = 0 := by
  simp [rootConst, corrected, roots, mixedForce, Roots.S]

theorem S_eq {i j k : I} (h : i ≠ j) (g : i ≠ k) :
    (D.roots Y).S Y i j k =
    D.angular (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) := by
  simp only [Roots.S, roots, if_neg h, if_neg g, angular]
  rfl

theorem pair_eq {i j : I} (h : i ≠ j) (ha : admissible Y) :
    rootPair (D.corrected Y) i j =
      (D.rad (edge (D.classes i) (D.classes j))).approx (gram Y i j) -
      (D.rad (edge (D.classes i) (D.classes j))).loss - D.base Y i j +
      (D.weight (D.classes i) (D.classes j) (gram Y i j) +
       D.weight (D.classes j) (D.classes i) (gram Y i j)) *
        (1 + gram Y i j) * ‖Y i - Y j‖⁻¹ / 2 := by
  have e (a b) : (D.roots Y).S Y a a b = 0 := by simp [Roots.S, roots]
  have e' (a b) : (D.roots Y).S Y a b a = 0 := by simp [Roots.S, roots]
  have f (a b : I) : mixedForce Y (D.weights Y) a a b = 0 := by simp [mixedForce]
  simp only [rootPair, corrected, Pi.sub_apply, e, e', f, self_force,
    coincident ha _ h, coincident ha _ h.symm, D.S_eq Y h h, D.S_eq Y h.symm h.symm,
    weights, base, basic, norm_sub_rev (Y j) (Y i),
    show gram Y j i = gram Y i j from real_inner_comm _ _,
    show ∀ i, gram Y i i = 1 from fun i => by simp [gram,ha.2]]
  ring

theorem radial_le (hv : D.Valid) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.778) {i j : I} (h : i < j) :
    D.base Y i j + rootPair (D.corrected Y) i j ≤ ‖Y i - Y j‖⁻¹ := by
  rw [D.pair_eq Y h.ne ha]
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  have hcl : D.classes j ≠ 2 := kind_ne D.d hj
  have hp := hv.radial (D.classes i) (D.classes j) (fun h => hcl h.2)
    (gram Y i j) ⟨gram_neg_one ha i j,hc i j h.ne⟩
  rw [rootlen ha] at hp
  linarith only [hp]

theorem term_le (hv : D.Valid) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.778) {i j k : I}
    (h : i ≠ j) (g : i ≠ k) :
    D.corrected Y i j k ≤
      D.term (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) := by
  rw [corrected, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, D.S_eq Y h g, mixed_eq _ _ h, term]
  have ht := hv.inv (gram Y i k) ⟨gram_neg_one ha i k,hc _ _ g⟩
  rw [rootlen ha] at ht
  have hb : |D.weight (D.classes i) (D.classes j) (gram Y i j)| ≤
      norm1 (D.directed (D.classes i) (D.classes j)) :=
    scaled_bound _ (arg_abs ⟨gram_neg_one ha i j,hc _ _ h⟩)
  simpa only [weights, force, neg_mul, sub_neg_eq_add] using
    add_le_add_right (estimate (mixed_abs ha i j k) hb ht)
      (D.angular (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k))

end Data
end T20.Valence

