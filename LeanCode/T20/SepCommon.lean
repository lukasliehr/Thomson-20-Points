import T20.SepInterpolate

open Finset
noncomputable section
namespace T20.Separation

/-- Symmetry can be certified after the endpoints have been interpolated.
Each third point can make its own choice of the smaller product. -/
theorem common_of_interpolation {Y : Config} (hy : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ 150.881568334) {lo hi cap θ : ℝ}
    (hb : ∀ i j, i ≠ j → gram Y i j < cap) (a b : AnchorWitness)
    (ha : a.completion lo hi) (hc : b.completion lo hi)
    (rect : ∀ t ∈ Set.Icc lo hi, ∀ r ∈ Set.Icc (-1) cap, ∀ s ∈ Set.Icc (-1) cap,
      r ≤ θ → (r+s)^2 ≤ 2+2*t → (r-s)^2 ≤ 2-2*t →
      0 < (hi-t)*a.point t r s + (t-lo)*b.point t r s)
    (sym : ∀ t ∈ Set.Icc lo hi, ∀ r s, (hi-t)*a.point t r s + (t-lo)*b.point t r s =
                     (hi-t)*a.point t s r + (t-lo)*b.point t s r)
    {i j : Label} (hij : i ≠ j) (ht : gram Y i j ∈ Set.Icc lo hi) :
    ∃ k ∈ others i j, θ ≤ gram Y i k ∧ θ ≤ gram Y j k := by
  by_contra h
  let t := gram Y i j
  have point (k : Label) (hk : k ∈ others i j) :
      0 < (hi-t)*a.point t (gram Y i k) (gram Y j k) +
          (t-lo)*b.point t (gram Y i k) (gram Y j k) := by
    have hr : gram Y i k ∈ Set.Icc (-1:ℝ) cap :=
      ⟨gram_neg_one hy i k,(hb i k (Ne.symm (mem_erase.mp (mem_erase.mp hk).2).1)).le⟩
    have hs' : gram Y j k ∈ Set.Icc (-1:ℝ) cap :=
      ⟨gram_neg_one hy j k,(hb j k (Ne.symm (mem_erase.mp hk).1)).le⟩
    have hp := anchor_projection hy i j k
    by_cases hi' : θ ≤ gram Y i k
    · have hj' : gram Y j k < θ := lt_of_not_ge fun hj' => h ⟨k,hk,hi',hj'⟩
      rw [sym _ ht]
      exact rect _ ht _ hs' _ hr hj'.le (by linarith only [hp.1]) (by linarith only [hp.2])
    · exact rect _ ht _ hr _ hs' (le_of_not_ge hi') hp.1 hp.2
  have hh := sum_pos point (card_pos.mp (by rw [others_card hij]; decide))
  have nonpos := add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (row_sum_nonpos hy hs hu a ha hij ht))
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (row_sum_nonpos hy hs hu b hc hij ht))
  exact (not_lt_of_ge nonpos) (by simpa only [sum_add_distrib, ← mul_sum, t] using hh)

end T20.Separation
