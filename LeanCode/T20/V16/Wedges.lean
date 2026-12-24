import T20.V16.Taxes
namespace T20.V16
open T20.Inner Finset CaseGeometry
noncomputable section
theorem shared_total (Y : Config) (F : Faceted Y) : (∑ i, ∑ j, shared Y F i j) = ∑ i, (degree Y F i : ℝ)^2 :=
  calc
    _ = ∑ i, ∑ k, contact Y F i k * (degree Y F k : ℝ) :=
      sum_congr rfl fun i _ =>
        have hh := sum_comm (s := univ) (t := univ)
          (f := fun j k : I => contact Y F i k * contact Y F j k)
        by simpa only [shared_sum,← mul_sum,contact_col] using hh
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul,contact_col,sq]

theorem pairs_shared {Y : Config} {F : Faceted Y} (hd : Degrees Y F) :
    pairs (shared Y F) = (wedgeCount F : ℝ) :=
  have he : (∑ i, ∑ j, shared Y F i j) = (∑ i, shared Y F i i) + 2 * pairs (shared Y F) :=
    Crossing.cross_split_sum _ (shared_swap Y F)
  have h (i : I) : (degree Y F i : ℝ)^2 = (degree Y F i : ℝ) + 2 * ((degree Y F i).choose 2 : ℕ) :=
    by
      have hl := hd.lower i
      have hu := hd.upper i
      interval_cases degree Y F i <;> norm_num [Nat.choose]
  by
    rw [shared_total] at he
    simp only [h,shared_self,sum_add_distrib,← mul_sum] at he
    exact (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (add_left_cancel he)).symm.trans
      (by simp only [degree,neighbors,wedgeCount,Nat.cast_sum])


end
end T20.V16
