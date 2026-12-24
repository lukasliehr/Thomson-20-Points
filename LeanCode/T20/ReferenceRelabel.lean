import T20.ReferenceHull
namespace T20.ReferenceHull

/-- Survey/reference labels to the original graph6 row, before the source-to-physical permutation. -/
def sourcePerm : Equiv.Perm (Fin 20) where
  toFun := ![0, 17, 13, 18, 12, 2, 3, 11, 9, 4, 19, 15, 10, 1, 8, 5, 16, 14, 7, 6]
  invFun := ![0, 13, 5, 6, 9, 15, 19, 18, 14, 8, 12, 7, 4, 2, 17, 11, 16, 1, 3, 10]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem sourcePerm_labels : ∀ i : Fin 20, (sourcePerm i).val = sourceLabels[i.val]! := by decide +kernel

theorem sourcePerm_graph (i j : Fin 20) (hne : i ≠ j) :
    sourceEdge (sourcePerm i) (sourcePerm j) = decide (19 ≤ orbit i j ∧ orbit i j < 26) := by
  rcases lt_or_gt_of_ne hne with h|h
  · have ⟨he,_,hb⟩ := match_terminal.2 i j h
    simpa only [sourcePerm_labels,hb,and_true] using he
  · have ⟨he,_,hb⟩ := match_terminal.2 j i h
    have sym : ∀ a b : Fin 20, sourceEdge (sourcePerm a) (sourcePerm b) = sourceEdge (sourcePerm b) (sourcePerm a) ∧ orbit a b = orbit b a := by decide +kernel
    rw [(sym i j).1,(sym i j).2]
    simpa only [sourcePerm_labels,hb,and_true] using he
#print axioms sourcePerm_graph
end T20.ReferenceHull
