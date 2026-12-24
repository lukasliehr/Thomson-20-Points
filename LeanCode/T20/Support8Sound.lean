import T20.SupportGrid8All
namespace T20.Support8
open Finset
noncomputable section
private def atCoord (a : C) (s : ℝ) := GridSupport.lerp s (low a) (high a)
private theorem upper_corner (a b c k : C) :
    GridSupport.cornerS (q:ℝ) (low a) (high a) (low b) (high b) (low c) (high c) k ≤ (nodeAt a b c k:ℝ)/S := by
  unfold GridSupport.cornerS GridSupport.corner nodeAt subnode low high
  cases hx : k.val.testBit 0 <;> cases hy : k.val.testBit 1 <;> cases hz : k.val.testBit 2 <;>
    simp only [hx,hy,hz,Bool.false_eq_true,if_false,if_true,↓reduceIte] <;> exact vertex_real (nodes _ _ _)

private theorem weighted_upper (a b c : C) (s t u : ℝ)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1) :
    GridSupport.support (q:ℝ) (atCoord a s) (atCoord b t) (atCoord c u) ≤
    FaceCell.mean (GridSupport.weight s t u) (fun k => (nodeAt a b c k:ℝ)/S) + (errQ a b c : ℝ) := by
  apply GridSupport.support_majorant _ _ _ _ _ _ _ _ _ _ _ _ hs ht hu (upper_corner a b c)
  simp [errQ]

/-- A realizable, support-feasible product triple cannot be discarded by
the static mask. The signed support-error bound is valid on the whole cell. -/
theorem support_cell (a b c : C) (s t u : ℝ) (hs : s ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1) (hstrong : ¬weak a b c)
    (feasible : 0 ≤ GridSupport.support (q:ℝ) (atCoord a s) (atCoord b t) (atCoord c u)) :
    0 ≤ err a b c ∧
    0 ≤ FaceCell.mean (GridSupport.weight s t u) (fun k => (nodeAt a b c k : ℝ)) + (err a b c : ℝ) := by
  have hnum := cells a b c
  have hub := weighted_upper a b c s t u hs ht hu
  have hnon := feasible.trans hub
  let w := GridSupport.weight s t u
  have w0 : ∀ k, 0 ≤ w k := GridSupport.weight_nonneg hs ht hu
  have w1 : ∑ k,w k=1 := GridSupport.weight_sum s t u
  by_cases rejected : err a b c < 0
  · have hbad := (show weak a b c ∨ _ from by simpa only [cellPass,if_pos rejected] using hnum).resolve_left hstrong
    let f := fun k => (nodeAt a b c k : ℝ)/S
    obtain ⟨j,_,hm⟩ := Finset.exists_max_image (univ : Finset C) f univ_nonempty
    have av : FaceCell.mean w f ≤ f j := calc
      _ ≤ ∑ k, w k*f j := sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hm _ (mem_univ k)) (w0 k))
      _ = _ := by rw [←sum_mul,w1,one_mul]
    have hr := (Rat.cast_lt (K := ℝ)).mpr (hbad j)
    push_cast at hr
    change f j + (errQ a b c : ℝ) < 0 at hr
    change 0 ≤ FaceCell.mean w f + (errQ a b c : ℝ) at hnon
    linarith only [hr,hnon,av]
  · refine ⟨le_of_not_gt rejected,?_⟩
    have herr : errQ a b c ≤ (err a b c:ℚ)/S := by simpa only [cellPass,if_neg rejected] using hnum
    have hv := (Rat.cast_le (K:=ℝ)).mpr herr
    push_cast at hv
    have avg : FaceCell.mean w (fun k => (nodeAt a b c k : ℝ)/S) =
        (FaceCell.mean w (fun k => (nodeAt a b c k : ℝ)))/(S:ℝ) := by
      unfold FaceCell.mean
      rw [Finset.sum_div]; exact sum_congr rfl fun k _ => by ring
    change 0 ≤ FaceCell.mean w (fun k => (nodeAt a b c k:ℝ)/S) + (errQ a b c:ℝ) at hnon
    rw [avg] at hnon
    change 0 ≤ FaceCell.mean w (fun k => (nodeAt a b c k:ℝ)) + (err a b c:ℝ)
    norm_num [S] at hnon hv ⊢
    linarith only [hnon,hv]
#print axioms support_cell
end
end T20.Support8
