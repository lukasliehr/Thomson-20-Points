import T20.SepBridge
open Finset
noncomputable section
namespace T20.Separation

def InterpolatedRect (a b : AnchorWitness) (lo hi : ℝ) : Prop :=
  ∀ t ∈ Set.Icc lo hi, ∀ r ∈ Set.Icc (-1) hi, ∀ s ∈ Set.Icc (-1) hi,
    (r+s)^2 ≤ 2+2*t → (r-s)^2 ≤ 2-2*t →
    0 < (hi-t)*a.point t r s + (t-lo)*b.point t r s

theorem row_sum_nonpos {Y : Config} (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ 150.881568334) {lo hi : ℝ} (a : AnchorWitness)
    (hc : a.completion lo hi) {i j : Label} (hij : i ≠ j)
    (ht : gram Y i j ∈ Set.Icc lo hi) :
    (∑ k ∈ others i j, a.point (gram Y i j) (gram Y i k) (gram Y j k)) ≤ 0 := by
  linarith only [hu, accum hy hs a hij, hc Y hy i j hij ht]

theorem lower_interpolated {Y : Config} (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ 150.881568334) {lo hi : ℝ} (a b : AnchorWitness)
    (ha : a.completion lo hi) (hb : b.completion lo hi) (hr : InterpolatedRect a b lo hi)
    (cap : ∀ i j, i ≠ j → gram Y i j < hi) :
    ∀ i j, i ≠ j → gram Y i j < lo := by
  intro i j hij
  refine lt_of_not_ge fun h => ?_
  have ht : gram Y i j ∈ Set.Icc lo hi := ⟨h, (cap i j hij).le⟩
  let t := gram Y i j
  have hu₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2)
    (row_sum_nonpos hy hs hu a ha hij ht)
  have hu₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1)
    (row_sum_nonpos hy hs hu b hb hij ht)
  have pos : 0 < ∑ k ∈ others i j, ((hi-t)*a.point t (gram Y i k) (gram Y j k) +
      (t-lo)*b.point t (gram Y i k) (gram Y j k)) :=
    sum_pos (fun k hk => hr _ ht _
      ⟨gram_neg_one hy i k,(cap i k (Ne.symm (mem_erase.mp (mem_erase.mp hk).2).1)).le⟩ _
      ⟨gram_neg_one hy j k,(cap j k (Ne.symm (mem_erase.mp hk).1)).le⟩
      (anchor_projection hy i j k).1 (anchor_projection hy i j k).2)
      (card_pos.mp (by rw [others_card hij]; decide))
  exact (not_lt_of_ge (add_nonpos hu₁ hu₂)) (by simpa only [sum_add_distrib, ← mul_sum, t] using pos)

end T20.Separation
