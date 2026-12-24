import T20.SepGap425Rect0
import T20.SepGap425Rect1
import T20.SepGap425Rect2
import T20.SepGap425Rect3
import T20.SepGap425Rect4
import T20.SepGap425Rect5
import T20.SepGap425Rect6
import T20.SepGap425Rect7
import T20.SepGap425Rect8
import T20.SepGap425Rect9
import T20.SepCap
noncomputable section
namespace T20.Separation
theorem common425 {Y : Config} (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ 150.881568334)
    {i j : Label} (hne : i ≠ j) (ht : gram Y i j∈Set.Icc ((1/10):ℝ) (14/25)) :
    ∃ k∈others i j, (17/40) ≤ gram Y i k ∧ (17/40) ≤ gram Y j k := by
  have cc : ∀ i j, i≠j → gram Y i j < (389/500) := by simpa only [show (0.778:ℝ)=(389/500) by norm_num] using cap0778 ha hs hu
  have row0 (h : gram Y i j ∈ Set.Icc ((257/500):ℝ) (14/25)) :=
    common_of_interpolation ha hs hu cc Gap425Row0E0.witness Gap425Row0E1.witness
      Gap425Row0E0.completion Gap425Row0E1.completion Gap425Sign1.rectangles
      (fun t ht r s => by rw [Gap425Row0E0.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2]),
        Gap425Row0E1.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2])]) hne h
  have row1 (h : gram Y i j ∈ Set.Icc ((117/250):ℝ) (257/500)) :=
    common_of_interpolation ha hs hu cc Gap425Row1E0.witness Gap425Row1E1.witness
      Gap425Row1E0.completion Gap425Row1E1.completion Gap425Sign2.rectangles
      (fun t ht r s => by rw [Gap425Row1E0.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2]),
        Gap425Row1E1.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2])]) hne h
  have row2 (h : gram Y i j ∈ Set.Icc ((211/500):ℝ) (117/250)) :=
    common_of_interpolation ha hs hu cc Gap425Row2E0.witness Gap425Row2E1.witness
      Gap425Row2E0.completion Gap425Row2E1.completion Gap425Sign3.rectangles
      (fun t ht r s => by rw [Gap425Row2E0.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2]),
        Gap425Row2E1.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2])]) hne h
  have row3 (h : gram Y i j ∈ Set.Icc ((47/125):ℝ) (211/500)) :=
    common_of_interpolation ha hs hu cc Gap425Row3E0.witness Gap425Row3E1.witness
      Gap425Row3E0.completion Gap425Row3E1.completion Gap425Sign4.rectangles
      (fun t ht r s => by rw [Gap425Row3E0.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2]),
        Gap425Row3E1.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2])]) hne h
  have row4 (h : gram Y i j ∈ Set.Icc ((33/100):ℝ) (47/125)) :=
    common_of_interpolation ha hs hu cc Gap425Row4E0.witness Gap425Row4E1.witness
      Gap425Row4E0.completion Gap425Row4E1.completion Gap425Sign5.rectangles
      (fun t ht r s => by rw [Gap425Row4E0.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2]),
        Gap425Row4E1.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2])]) hne h
  have row5 (h : gram Y i j ∈ Set.Icc ((71/250):ℝ) (33/100)) :=
    common_of_interpolation ha hs hu cc Gap425Row5E0.witness Gap425Row5E1.witness
      Gap425Row5E0.completion Gap425Row5E1.completion Gap425Sign6.rectangles
      (fun t ht r s => by rw [Gap425Row5E0.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2]),
        Gap425Row5E1.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2])]) hne h
  have row6 (h : gram Y i j ∈ Set.Icc ((119/500):ℝ) (71/250)) :=
    common_of_interpolation ha hs hu cc Gap425Row6E0.witness Gap425Row6E1.witness
      Gap425Row6E0.completion Gap425Row6E1.completion Gap425Sign7.rectangles
      (fun t ht r s => by rw [Gap425Row6E0.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2]),
        Gap425Row6E1.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2])]) hne h
  have row7 (h : gram Y i j ∈ Set.Icc ((24/125):ℝ) (119/500)) :=
    common_of_interpolation ha hs hu cc Gap425Row7E0.witness Gap425Row7E1.witness
      Gap425Row7E0.completion Gap425Row7E1.completion Gap425Sign8.rectangles
      (fun t ht r s => by rw [Gap425Row7E0.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2]),
        Gap425Row7E1.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2])]) hne h
  have row8 (h : gram Y i j ∈ Set.Icc ((73/500):ℝ) (24/125)) :=
    common_of_interpolation ha hs hu cc Gap425Row8E0.witness Gap425Row8E1.witness
      Gap425Row8E0.completion Gap425Row8E1.completion Gap425Sign9.rectangles
      (fun t ht r s => by rw [Gap425Row8E0.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2]),
        Gap425Row8E1.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2])]) hne h
  have row9 (h : gram Y i j ∈ Set.Icc ((1/10):ℝ) (73/500)) :=
    common_of_interpolation ha hs hu cc Gap425Row9E0.witness Gap425Row9E1.witness
      Gap425Row9E0.completion Gap425Row9E1.completion Gap425Sign10.rectangles
      (fun t ht r s => by rw [Gap425Row9E0.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2]),
        Gap425Row9E1.point_swap t r s (by linarith [ht.1]) (by linarith [ht.2])]) hne h
  by_cases h9 : gram Y i j ≤ (73/500)
  · exact row9 ⟨ht.1,h9⟩
  by_cases h8 : gram Y i j ≤ (24/125)
  · exact row8 ⟨(le_of_not_ge h9),h8⟩
  by_cases h7 : gram Y i j ≤ (119/500)
  · exact row7 ⟨(le_of_not_ge h8),h7⟩
  by_cases h6 : gram Y i j ≤ (71/250)
  · exact row6 ⟨(le_of_not_ge h7),h6⟩
  by_cases h5 : gram Y i j ≤ (33/100)
  · exact row5 ⟨(le_of_not_ge h6),h5⟩
  by_cases h4 : gram Y i j ≤ (47/125)
  · exact row4 ⟨(le_of_not_ge h5),h4⟩
  by_cases h3 : gram Y i j ≤ (211/500)
  · exact row3 ⟨(le_of_not_ge h4),h3⟩
  by_cases h2 : gram Y i j ≤ (117/250)
  · exact row2 ⟨(le_of_not_ge h3),h2⟩
  by_cases h1 : gram Y i j ≤ (257/500)
  · exact row1 ⟨(le_of_not_ge h2),h1⟩
  exact row0 ⟨le_of_not_ge h1,ht.2⟩
theorem minimizer_common425 {Y : Config} (ha : minimizes Y) {i j : Label} (hne : i≠j)
    (ht : gram Y i j∈Set.Icc ((1/10):ℝ) (14/25)) :
    ∃ k∈others i j, (17/40)≤gram Y i k ∧ (17/40)≤gram Y j k :=
  common425 ha.1 (stationary_of_minimizes ha) (minimizer_ceiling ha).le hne ht
#print axioms minimizer_common425
end T20.Separation
