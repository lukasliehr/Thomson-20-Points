import T20.SepGapRectangle
import T20.SepModes
noncomputable section
namespace T20.Separation.GapSym
theorem swapA (r s : ℝ) : axisA r s=axisA s r := by unfold axisA; ring
theorem swapX (p r s : ℝ) : azX (axisB r s) p=azX (axisB s r) p := by unfold azX axisB; ring
theorem m1_0 (t r s : ℝ) :
    mode1m0 (axisA r s) (axisB r s) (1+t) (1-t) = mode1m0 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode1m0,swapA r s,swapX _ r s]
theorem m2_0 (t r s : ℝ) :
    mode2m0 (axisA r s) (axisB r s) (1+t) (1-t) = mode2m0 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode2m0,swapA r s,swapX _ r s]
theorem m2_2 (t r s : ℝ) :
    mode2m2 (axisA r s) (axisB r s) (1+t) (1-t) = mode2m2 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode2m2,swapA r s,swapX _ r s]
theorem m3_0 (t r s : ℝ) :
    mode3m0 (axisA r s) (axisB r s) (1+t) (1-t) = mode3m0 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode3m0,swapA r s,swapX _ r s]
theorem m3_2 (t r s : ℝ) :
    mode3m2 (axisA r s) (axisB r s) (1+t) (1-t) = mode3m2 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode3m2,swapA r s,swapX _ r s]
theorem m4_0 (t r s : ℝ) :
    mode4m0 (axisA r s) (axisB r s) (1+t) (1-t) = mode4m0 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode4m0,swapA r s,swapX _ r s]
theorem m4_2 (t r s : ℝ) :
    mode4m2 (axisA r s) (axisB r s) (1+t) (1-t) = mode4m2 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode4m2,swapA r s,swapX _ r s]
theorem m4_4 (t r s : ℝ) :
    mode4m4 (axisA r s) (axisB r s) (1+t) (1-t) = mode4m4 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode4m4,swapA r s,swapX _ r s]
theorem m5_0 (t r s : ℝ) :
    mode5m0 (axisA r s) (axisB r s) (1+t) (1-t) = mode5m0 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode5m0,swapA r s,swapX _ r s]
theorem m5_2 (t r s : ℝ) :
    mode5m2 (axisA r s) (axisB r s) (1+t) (1-t) = mode5m2 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode5m2,swapA r s,swapX _ r s]
theorem m5_4 (t r s : ℝ) :
    mode5m4 (axisA r s) (axisB r s) (1+t) (1-t) = mode5m4 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode5m4,swapA r s,swapX _ r s]
theorem m6_0 (t r s : ℝ) :
    mode6m0 (axisA r s) (axisB r s) (1+t) (1-t) = mode6m0 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode6m0,swapA r s,swapX _ r s]
theorem m6_2 (t r s : ℝ) :
    mode6m2 (axisA r s) (axisB r s) (1+t) (1-t) = mode6m2 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode6m2,swapA r s,swapX _ r s]
theorem m6_4 (t r s : ℝ) :
    mode6m4 (axisA r s) (axisB r s) (1+t) (1-t) = mode6m4 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode6m4,swapA r s,swapX _ r s]
theorem m6_6 (t r s : ℝ) :
    mode6m6 (axisA r s) (axisB r s) (1+t) (1-t) = mode6m6 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode6m6,swapA r s,swapX _ r s]
theorem m7_0 (t r s : ℝ) :
    mode7m0 (axisA r s) (axisB r s) (1+t) (1-t) = mode7m0 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode7m0,swapA r s,swapX _ r s]
theorem m7_2 (t r s : ℝ) :
    mode7m2 (axisA r s) (axisB r s) (1+t) (1-t) = mode7m2 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode7m2,swapA r s,swapX _ r s]
theorem m7_4 (t r s : ℝ) :
    mode7m4 (axisA r s) (axisB r s) (1+t) (1-t) = mode7m4 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode7m4,swapA r s,swapX _ r s]
theorem m7_6 (t r s : ℝ) :
    mode7m6 (axisA r s) (axisB r s) (1+t) (1-t) = mode7m6 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode7m6,swapA r s,swapX _ r s]
theorem m9_0 (t r s : ℝ) :
    mode9m0 (axisA r s) (axisB r s) (1+t) (1-t) = mode9m0 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode9m0,swapA r s,swapX _ r s]
theorem m9_2 (t r s : ℝ) :
    mode9m2 (axisA r s) (axisB r s) (1+t) (1-t) = mode9m2 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode9m2,swapA r s,swapX _ r s]
theorem m9_4 (t r s : ℝ) :
    mode9m4 (axisA r s) (axisB r s) (1+t) (1-t) = mode9m4 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode9m4,swapA r s,swapX _ r s]
theorem m9_6 (t r s : ℝ) :
    mode9m6 (axisA r s) (axisB r s) (1+t) (1-t) = mode9m6 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode9m6,swapA r s,swapX _ r s]
theorem m9_8 (t r s : ℝ) :
    mode9m8 (axisA r s) (axisB r s) (1+t) (1-t) = mode9m8 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode9m8,swapA r s,swapX _ r s]
theorem m10_0 (t r s : ℝ) :
    mode10m0 (axisA r s) (axisB r s) (1+t) (1-t) = mode10m0 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode10m0,swapA r s,swapX _ r s]
theorem m10_2 (t r s : ℝ) :
    mode10m2 (axisA r s) (axisB r s) (1+t) (1-t) = mode10m2 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode10m2,swapA r s,swapX _ r s]
theorem m10_4 (t r s : ℝ) :
    mode10m4 (axisA r s) (axisB r s) (1+t) (1-t) = mode10m4 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode10m4,swapA r s,swapX _ r s]
theorem m10_6 (t r s : ℝ) :
    mode10m6 (axisA r s) (axisB r s) (1+t) (1-t) = mode10m6 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode10m6,swapA r s,swapX _ r s]
theorem m10_8 (t r s : ℝ) :
    mode10m8 (axisA r s) (axisB r s) (1+t) (1-t) = mode10m8 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode10m8,swapA r s,swapX _ r s]
theorem m10_10 (t r s : ℝ) :
    mode10m10 (axisA r s) (axisB r s) (1+t) (1-t) = mode10m10 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode10m10,swapA r s,swapX _ r s]
theorem m11_0 (t r s : ℝ) :
    mode11m0 (axisA r s) (axisB r s) (1+t) (1-t) = mode11m0 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode11m0,swapA r s,swapX _ r s]
theorem m11_2 (t r s : ℝ) :
    mode11m2 (axisA r s) (axisB r s) (1+t) (1-t) = mode11m2 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode11m2,swapA r s,swapX _ r s]
theorem m11_4 (t r s : ℝ) :
    mode11m4 (axisA r s) (axisB r s) (1+t) (1-t) = mode11m4 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode11m4,swapA r s,swapX _ r s]
theorem m11_6 (t r s : ℝ) :
    mode11m6 (axisA r s) (axisB r s) (1+t) (1-t) = mode11m6 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode11m6,swapA r s,swapX _ r s]
theorem m11_8 (t r s : ℝ) :
    mode11m8 (axisA r s) (axisB r s) (1+t) (1-t) = mode11m8 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode11m8,swapA r s,swapX _ r s]
theorem m11_10 (t r s : ℝ) :
    mode11m10 (axisA r s) (axisB r s) (1+t) (1-t) = mode11m10 (axisA s r) (axisB s r) (1+t) (1-t) := by
  simp only [mode11m10,swapA r s,swapX _ r s]
end T20.Separation.GapSym
