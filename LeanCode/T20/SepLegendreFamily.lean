import T20.SepLeg0
import T20.SepLeg1
import T20.SepLeg2
import T20.SepLeg3
import T20.SepLeg4
import T20.SepLeg5
import T20.SepLeg6
import T20.SepLeg7
import T20.SepLeg8
import T20.SepLeg9
import T20.SepLeg10
import T20.SepLeg11
import T20.SepLeg12
import T20.SepLeg13
import T20.SepLeg14
import T20.SepLeg15
import T20.SepLeg16
import T20.SepLeg17
import T20.SepLeg18
import T20.SepLeg19
import T20.SepLeg20
import T20.SepLeg21
import T20.SepLeg22
import T20.SepLeg23
import T20.SepLeg24
noncomputable section
namespace T20.Rank.Zonal
open scoped RealInnerProductSpace

def legendreValue (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | k+2 => (((2*k+3:ℕ):ℝ)*x*legendreValue x (k+1)-((k+1:ℕ):ℝ)*legendreValue x k)/((k+2:ℕ):ℝ)

theorem recurrence0 (x : ℝ) : legendreValue x 0 = leg0.val x := by norm_num [legendreValue,leg0,Formula.val,eval]
theorem recurrence1 (x : ℝ) : legendreValue x 1 = leg1.val x := by norm_num [legendreValue,leg1,Formula.val,eval]
theorem recurrence2 (x : ℝ) : legendreValue x 2 = leg2.val x := by
  rw [legendreValue,recurrence1,recurrence0]
  norm_num [leg2,leg1,leg0,Formula.val,eval] <;> ring
theorem recurrence3 (x : ℝ) : legendreValue x 3 = leg3.val x := by
  rw [legendreValue,recurrence2,recurrence1]
  norm_num [leg3,leg2,leg1,Formula.val,eval] <;> ring
theorem recurrence4 (x : ℝ) : legendreValue x 4 = leg4.val x := by
  rw [legendreValue,recurrence3,recurrence2]
  norm_num [leg4,leg3,leg2,Formula.val,eval] <;> ring
theorem recurrence5 (x : ℝ) : legendreValue x 5 = leg5.val x := by
  rw [legendreValue,recurrence4,recurrence3]
  norm_num [leg5,leg4,leg3,Formula.val,eval] <;> ring
theorem recurrence6 (x : ℝ) : legendreValue x 6 = leg6.val x := by
  rw [legendreValue,recurrence5,recurrence4]
  norm_num [leg6,leg5,leg4,Formula.val,eval] <;> ring
theorem recurrence7 (x : ℝ) : legendreValue x 7 = leg7.val x := by
  rw [legendreValue,recurrence6,recurrence5]
  norm_num [leg7,leg6,leg5,Formula.val,eval] <;> ring
theorem recurrence8 (x : ℝ) : legendreValue x 8 = leg8.val x := by
  rw [legendreValue,recurrence7,recurrence6]
  norm_num [leg8,leg7,leg6,Formula.val,eval] <;> ring
theorem recurrence9 (x : ℝ) : legendreValue x 9 = leg9.val x := by
  rw [legendreValue,recurrence8,recurrence7]
  norm_num [leg9,leg8,leg7,Formula.val,eval] <;> ring
theorem recurrence10 (x : ℝ) : legendreValue x 10 = leg10.val x := by
  rw [legendreValue,recurrence9,recurrence8]
  norm_num [leg10,leg9,leg8,Formula.val,eval] <;> ring
theorem recurrence11 (x : ℝ) : legendreValue x 11 = leg11.val x := by
  rw [legendreValue,recurrence10,recurrence9]
  norm_num [leg11,leg10,leg9,Formula.val,eval] <;> ring
theorem recurrence12 (x : ℝ) : legendreValue x 12 = leg12.val x := by
  rw [legendreValue,recurrence11,recurrence10]
  norm_num [leg12,leg11,leg10,Formula.val,eval] <;> ring
theorem recurrence13 (x : ℝ) : legendreValue x 13 = leg13.val x := by
  rw [legendreValue,recurrence12,recurrence11]
  norm_num [leg13,leg12,leg11,Formula.val,eval] <;> ring
theorem recurrence14 (x : ℝ) : legendreValue x 14 = leg14.val x := by
  rw [legendreValue,recurrence13,recurrence12]
  norm_num [leg14,leg13,leg12,Formula.val,eval] <;> ring
theorem recurrence15 (x : ℝ) : legendreValue x 15 = leg15.val x := by
  rw [legendreValue,recurrence14,recurrence13]
  norm_num [leg15,leg14,leg13,Formula.val,eval] <;> ring
theorem recurrence16 (x : ℝ) : legendreValue x 16 = leg16.val x := by
  rw [legendreValue,recurrence15,recurrence14]
  norm_num [leg16,leg15,leg14,Formula.val,eval] <;> ring
theorem recurrence17 (x : ℝ) : legendreValue x 17 = leg17.val x := by
  rw [legendreValue,recurrence16,recurrence15]
  norm_num [leg17,leg16,leg15,Formula.val,eval] <;> ring
theorem recurrence18 (x : ℝ) : legendreValue x 18 = leg18.val x := by
  rw [legendreValue,recurrence17,recurrence16]
  norm_num [leg18,leg17,leg16,Formula.val,eval] <;> ring
theorem recurrence19 (x : ℝ) : legendreValue x 19 = leg19.val x := by
  rw [legendreValue,recurrence18,recurrence17]
  norm_num [leg19,leg18,leg17,Formula.val,eval] <;> ring
theorem recurrence20 (x : ℝ) : legendreValue x 20 = leg20.val x := by
  rw [legendreValue,recurrence19,recurrence18]
  norm_num [leg20,leg19,leg18,Formula.val,eval] <;> ring
theorem recurrence21 (x : ℝ) : legendreValue x 21 = leg21.val x := by
  rw [legendreValue,recurrence20,recurrence19]
  norm_num [leg21,leg20,leg19,Formula.val,eval] <;> ring
theorem recurrence22 (x : ℝ) : legendreValue x 22 = leg22.val x := by
  rw [legendreValue,recurrence21,recurrence20]
  norm_num [leg22,leg21,leg20,Formula.val,eval] <;> ring
theorem recurrence23 (x : ℝ) : legendreValue x 23 = leg23.val x := by
  rw [legendreValue,recurrence22,recurrence21]
  norm_num [leg23,leg22,leg21,Formula.val,eval] <;> ring
theorem recurrence24 (x : ℝ) : legendreValue x 24 = leg24.val x := by
  rw [legendreValue,recurrence23,recurrence22]
  norm_num [leg24,leg23,leg22,Formula.val,eval] <;> ring
def legendreBank : Fin 25 → Formula := ![leg0,leg1,leg2,leg3,leg4,leg5,leg6,leg7,leg8,leg9,leg10,leg11,leg12,leg13,leg14,leg15,leg16,leg17,leg18,leg19,leg20,leg21,leg22,leg23,leg24]
theorem bank_value (n : Fin 25) (x : ℝ) : legendreValue x n = (legendreBank n).val x := by
  fin_cases n
  · exact recurrence0 x
  · exact recurrence1 x
  · exact recurrence2 x
  · exact recurrence3 x
  · exact recurrence4 x
  · exact recurrence5 x
  · exact recurrence6 x
  · exact recurrence7 x
  · exact recurrence8 x
  · exact recurrence9 x
  · exact recurrence10 x
  · exact recurrence11 x
  · exact recurrence12 x
  · exact recurrence13 x
  · exact recurrence14 x
  · exact recurrence15 x
  · exact recurrence16 x
  · exact recurrence17 x
  · exact recurrence18 x
  · exact recurrence19 x
  · exact recurrence20 x
  · exact recurrence21 x
  · exact recurrence22 x
  · exact recurrence23 x
  · exact recurrence24 x
theorem bank_valid (n : Fin 25) : ∃ w, NumericValid (legendreBank n) w := by
  fin_cases n
  · exact ⟨_,leg0_wide⟩
  · exact ⟨_,valid_of_original leg1_ok⟩
  · exact ⟨_,valid_of_original leg2_ok⟩
  · exact ⟨_,valid_of_original leg3_ok⟩
  · exact ⟨_,valid_of_original leg4_ok⟩
  · exact ⟨_,valid_of_original leg5_ok⟩
  · exact ⟨_,valid_of_original leg6_ok⟩
  · exact ⟨_,valid_of_original leg7_ok⟩
  · exact ⟨_,valid_of_original leg8_ok⟩
  · exact ⟨_,valid_of_original leg9_ok⟩
  · exact ⟨_,valid_of_original leg10_ok⟩
  · exact ⟨_,valid_of_original leg11_ok⟩
  · exact ⟨_,valid_of_original leg12_ok⟩
  · exact ⟨_,leg13_wide⟩
  · exact ⟨_,leg14_wide⟩
  · exact ⟨_,valid_of_original leg15_ok⟩
  · exact ⟨_,leg16_wide⟩
  · exact ⟨_,leg17_wide⟩
  · exact ⟨_,leg18_wide⟩
  · exact ⟨_,leg19_wide⟩
  · exact ⟨_,leg20_wide⟩
  · exact ⟨_,leg21_wide⟩
  · exact ⟨_,leg22_wide⟩
  · exact ⟨_,leg23_wide⟩
  · exact ⟨_,leg24_wide⟩
theorem legendre_one (n : Fin 25) : legendreValue 1 n = 1 := by
  obtain ⟨w,h⟩ := bank_valid n
  rw [bank_value n,wide_one h]

theorem legendre_positive {ι : Type*} (n : Fin 25) (s : Finset ι) (Y : ι → V)
    (hy : ∀ i,‖Y i‖=1) (a : ι → ℝ) :
    0≤∑ i∈s,∑ j∈s,a i*a j*legendreValue ⟪Y i,Y j⟫ n := by
  obtain ⟨w,h⟩ := bank_valid n
  simpa only [bank_value n] using (wide_psd h s Y hy a)
#print axioms legendre_positive
end T20.Rank.Zonal
