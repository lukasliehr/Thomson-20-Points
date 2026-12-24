import T20.MarkedPolynomial

namespace T20.Marked
open Finset
noncomputable section

/-- No invariance of the values on the marked orbit is required. A set of k
small products would exhaust the energy budget by the k-th scalar comparison. -/
theorem rank_bound {ι : Type*} [DecidableEq ι] (m : Mark) (E : ℝ)
    (O : Finset ι) (t : ι → ℝ) (k : Nat) (kpos : 0 < k) (q : ℝ)
    (box : ∀ i ∈ O, (m.lo:ℝ) ≤ t i ∧ t i ≤ (m.hi:ℝ)) (width : m.lo < m.hi)
    (cut : ∀ x : ℝ, (m.lo:ℝ) ≤ x → x ≤ q → (ceiling:ℝ) < (m.base:ℝ)+ k*ev (1000*x) m.price)
    (lower : (m.base:ℝ) + ∑ i ∈ O, ev (1000*t i) m.price ≤ E) (upper : E ≤ (ceiling:ℝ)) :
    (O.filter (fun i => t i ≤ q)).card < k := by
  by_contra! h
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq h
  have subset : S ⊆ O := hS.trans (filter_subset _ _)
  have nonempty : S.Nonempty := card_pos.mp (hcard.symm ▸ kpos)
  have price (i) (hi : i ∈ O) : 0 ≤ ev (1000*t i) m.price := by
    apply price_nonneg
    have w : 0 < (m.hi:ℝ)-(m.lo:ℝ) := sub_pos.mpr ((Rat.cast_lt (K := ℝ)).mpr width)
    have form : ev (1000*t i) m.axis = (2*t i-((m.lo:ℝ)+m.hi))/((m.hi:ℝ)-m.lo) := by
      simp [Mark.axis,ev]
      field_simp [ne_of_gt w]
      <;> ring
    rw [form,abs_le]
    constructor
    · apply (le_div_iff₀ w).2
      linarith only [(box i hi).1]
    · apply (div_le_iff₀ w).2
      linarith only [(box i hi).2]
  have hlt : ∀ i ∈ S, (ceiling:ℝ)-(m.base:ℝ) < k * ev (1000*t i) m.price := by
    intro i h
    have h' := mem_filter.mp (hS h)
    linarith only [cut (t i) (box i h'.1).1 h'.2]
  have hsum := sum_lt_sum_of_nonempty nonempty hlt
  simp only [sum_const,nsmul_eq_mul,hcard,← mul_sum] at hsum
  have hq := (mul_lt_mul_iff_right₀ (show 0 < (k:ℝ) by exact_mod_cast kpos)).mp hsum
  have he := sum_le_sum_of_subset_of_nonneg subset (fun i hi _ => price i hi)
  linarith only [hq,he,lower,upper]

end
end T20.Marked
