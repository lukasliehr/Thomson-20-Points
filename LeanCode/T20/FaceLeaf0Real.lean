import T20.FaceLeaf0Book
namespace T20.FaceLeaf0
noncomputable section
open Finset
private theorem total_eq (f : Nat → ℤ) (n : Nat) : FacePilot.total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [FacePilot.total]
  | succ n ih => rw [FacePilot.total,ih,sum_range_succ]

theorem angle_rounding (w : Int) : (w:ℝ)*Real.pi*2048 ≤ (angleCost w:ℝ) := by
  let p : ℤ := if 0 ≤ w then 6746518853 else 6746518852
  have hu : Real.pi * 2147483648 ≤ 6746518853 := by linarith only [Real.pi_lt_d20]
  have hl : (6746518852:ℝ) ≤ Real.pi * 2147483648 := by linarith only [Real.pi_gt_d20]
  have h : (w:ℝ)*(Real.pi*2147483648) ≤ (w:ℝ)*(p:ℝ) := by
    by_cases hw : 0 ≤ w
    · simp only [p,if_pos hw,Int.cast_ofNat]; exact mul_le_mul_of_nonneg_left hu (by exact_mod_cast hw)
    · simp only [p,if_neg hw,Int.cast_ofNat]; exact mul_le_mul_of_nonpos_left hl (by exact_mod_cast (le_of_not_ge hw))
  have ce : w*p ≤ angleCost w * 1048576 := by
    change w*p ≤ ((w*p+1048575)/1048576)*1048576
    omega
  have c : (w:ℝ)*(p:ℝ) ≤ (angleCost w:ℝ)*1048576 := by exact_mod_cast ce
  linarith only [h,c]

theorem trace_bound : (Data.trace:ℝ) ≤ -(∑ i ∈ range 500,(X i:ℝ)^2)/64 := by
  have h := Int.ediv_mul_le (-(FacePilot.total (fun i => X i * X i) 500)) (show (64:ℤ) ≠ 0 by decide)
  rw [← corrections.1,total_eq] at h
  have hr : (Data.trace:ℝ)*64 ≤ -(∑ i ∈ range 500,(X i:ℝ)^2) := by
    exact_mod_cast (show Data.trace * 64 ≤ -(∑ i ∈ range 500, X i^2) by simpa only [sq] using h)
  linarith only [hr]

theorem angle_bound : (Data.angle:ℝ) ≤ -(∑ i ∈ range 20, (X (500+i):ℝ)*Real.pi*2048) := by
  rw [corrections.2.1,total_eq,Int.cast_neg,Int.cast_sum]
  exact neg_le_neg (sum_le_sum fun i _ => angle_rounding _)

/-- Assemble real contributions at the certificate scale. -/
theorem ceiling_of_contributions (nonedge : Nat → ℝ) (face : Nat → ℝ)
    (hn : ∀ i < 190, (fee i:ℝ) ≤ nonedge i) (hf : ∀ f < 36, (faceMin f:ℝ) ≤ face f) :
    (150881568334:ℝ)/10^9 <
    (-(∑ i ∈ range 500,(X i:ℝ)^2)/64 - (∑ i ∈ range 20,(X (500+i):ℝ)*Real.pi*2048) +
      (∑ i ∈ range 190, nonedge i) + ∑ f ∈ range 36,face f)/2^36 := by
  have t := sum_and_ceiling.1
  rw [total_eq,total_eq] at t
  have e : (Data.trace:ℝ)+(Data.angle:ℝ)+(∑ i ∈ range 190,(fee i:ℝ))+(∑ f ∈ range 36,(faceMin f:ℝ)) = (Data.total:ℝ) := by exact_mod_cast t
  have z : (Data.total:ℝ)*10^9 > 150881568334*(2:ℝ)^36 := by exact_mod_cast sum_and_ceiling.2
  have m := sum_le_sum (s := range 190) fun i hi => hn i (mem_range.mp hi)
  have n := sum_le_sum (s := range 36) fun i hi => hf i (mem_range.mp hi)
  linarith only [trace_bound,angle_bound,e,z,m,n]
#print axioms ceiling_of_contributions
end
end T20.FaceLeaf0
