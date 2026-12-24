import T20.SepAnchors

/-! Analytic implication of the anchored minorants and the strict rectangle inequalities. -/
open Finset
noncomputable section
namespace T20.Separation

/-- A witness takes the radial pair multiplier, the constant after deducting
the diagonal and completion costs, and the linear contribution at the third site. -/
structure AnchorWitness where
  c : ℝ
  base : ℝ → ℝ
  lin : ℝ → ℝ → ℝ → ℝ

def AnchorWitness.point (w : AnchorWitness) (t r s : ℝ) : ℝ :=
  (1+w.c*(1+t))*coul t + w.base t - 150.881568334 +
  18*(coul r + coul s + w.lin t r s +
    w.c * ((s-t*r)*coul r^3 + (r-t*s)*coul s^3))

def AnchorWitness.completion (w : AnchorWitness) (lo hi : ℝ) : Prop :=
  ∀ (Y : Config), admissible Y → ∀ i j, i ≠ j → gram Y i j ∈ Set.Icc lo hi →
    w.base (gram Y i j) + (∑ k ∈ others i j, w.lin (gram Y i j) (gram Y i k) (gram Y j k)) ≤
      restEnergy Y i j

def AnchorWitness.rectangles (w : AnchorWitness) (lo hi b : ℝ) : Prop :=
  ∀ t ∈ Set.Icc lo hi, ∀ r ∈ Set.Icc (-1) b, ∀ s ∈ Set.Icc (-1) b,
    (r+s)^2 ≤ 2+2*t → (r-s)^2 ≤ 2-2*t → 0 < w.point t r s

theorem residual_eq {Y : Config} (hy : admissible Y) (i j k : Label) :
    (gram Y j k - gram Y i j * gram Y i k)*coul (gram Y i k)^3 +
    (gram Y i k - gram Y i j * gram Y j k)*coul (gram Y j k)^3 =
    residual Y i j k := by
  rw [residual, forceProj, forceProj, gram_symm Y j i, inv_coul hy, inv_coul hy]

theorem accum {Y : Config} (hy : admissible Y) (hs : stationary Y)
    (w : AnchorWitness) {i j : Label} (hij : i ≠ j) :
    (∑ k ∈ others i j, w.point (gram Y i j) (gram Y i k) (gram Y j k)) =
      18 * (energy Y - 150.881568334 + w.base (gram Y i j) +
        (∑ k ∈ others i j, w.lin (gram Y i j) (gram Y i k) (gram Y j k)) - restEnergy Y i j) := by
  simp only [AnchorWitness.point, residual_eq hy]
  simp only [inv_coul hy, sum_add_distrib, sum_const,
    others_card hij, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]
  have hr := rest_split Y hij
  rw [sum_add_distrib] at hr
  linear_combination (18*w.c) * anchor_balance hy hs hij - 18 * hr

theorem gram_neg_one {Y : Config} (hy : admissible Y) (i k : Label) : -1 ≤ gram Y i k := by
  rw [gram_chord hy]
  nlinarith [norm_sub_le (Y i) (Y k), norm_nonneg (Y i - Y k), hy.2 i, hy.2 k]

def Band (lo hi : ℝ) : Prop :=
  ∃ w : AnchorWitness, w.completion lo hi ∧ w.rectangles lo hi hi

theorem pos_sum {Y : Config} (hy : admissible Y)
    {lo hi : ℝ} {w : AnchorWitness} (hrect : w.rectangles lo hi hi)
    (cap : ∀ i j, i ≠ j → gram Y i j < hi)
    {i j : Label} (hij : i ≠ j) (ht : gram Y i j ∈ Set.Icc lo hi) :
    0 < ∑ k ∈ others i j, w.point (gram Y i j) (gram Y i k) (gram Y j k) := by
  refine sum_pos ?_ (card_pos.mp (by rw [others_card hij]; decide))
  exact fun k hk => hrect _ ht _
    ⟨gram_neg_one hy i k, (cap i k (Ne.symm (mem_erase.mp (mem_erase.mp hk).2).1)).le⟩ _
    ⟨gram_neg_one hy j k, (cap j k (Ne.symm (mem_erase.mp hk).1)).le⟩
    (anchor_projection hy i j k).1 (anchor_projection hy i j k).2

theorem lower_band {Y : Config} (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ 150.881568334) {lo hi : ℝ} (hb : Band lo hi)
    (cap : ∀ i j, i ≠ j → gram Y i j < hi) :
    ∀ i j, i ≠ j → gram Y i j < lo := by
  obtain ⟨w, hcomp, hrect⟩ := hb
  intro i j hij
  refine lt_of_not_ge fun h => ?_
  linarith only [hu, pos_sum hy hrect cap hij ⟨h, (cap i j hij).le⟩,
    accum hy hs w hij, hcomp Y hy i j hij ⟨h, (cap i j hij).le⟩]

end T20.Separation
