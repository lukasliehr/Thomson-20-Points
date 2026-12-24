import T20.SepRect0
import T20.SepRect1
import T20.SepRect2
import T20.SepRect3
import T20.SepRect4
import T20.SepTrial
noncomputable section
namespace T20.Separation
theorem cap0778 {Y : Config} (hy : admissible Y) (hs : stationary Y) (hu : energy Y ≤ 150.881568334) :
    ∀ i j, i ≠ j → gram Y i j < 0.778 := by
  have cap0 : ∀ i j, i ≠ j → gram Y i j < 17/20 := by
    simpa only [show (0.85:ℝ)=17/20 by norm_num] using cap085 hy hu
  have cap1 := lower_interpolated hy hs hu _ _ Row0E0.completion Row0E1.completion Sign1.rectangles cap0
  have cap2 := lower_interpolated hy hs hu _ _ Row1E0.completion Row1E1.completion Sign2.rectangles cap1
  have cap3 := lower_interpolated hy hs hu _ _ Row2E0.completion Row2E1.completion Sign3.rectangles cap2
  have cap4 := lower_interpolated hy hs hu _ _ Row3E0.completion Row3E1.completion Sign4.rectangles cap3
  have cap5 := lower_interpolated hy hs hu _ _ Row4E0.completion Row4E1.completion Sign5.rectangles cap4
  simpa only [show (389/500:ℝ)=0.778 by norm_num] using cap5
theorem minimizer_cap0778 {Y : Config} (hy : minimizes Y) (i j : Fin 20) (hij : i ≠ j) :
    inner ℝ (Y i) (Y j) < 0.778 :=
  cap0778 hy.1 (stationary_of_minimizes hy) (minimizer_ceiling hy).le i j hij
#print axioms cap0778
#print axioms minimizer_cap0778
end T20.Separation
