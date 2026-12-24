import T20.Rank.BulkLinesBundle

namespace T20.Rank.Bulk.Block
open FaceControl Finset FaceBanks FaceBanks.Aligned
noncomputable section
set_option maxRecDepth 120000
set_option maxHeartbeats 400000
set_option Elab.async false

def smallRows (w : ℕ) (b : Bool) :=
  Scatter.smallRow (row w 0) && Scatter.smallRow (row w 1) &&
  Scatter.smallRow (row w 2) && Scatter.smallRow (row w 3) &&
  (!b || (Scatter.smallRow (row w 4) && Scatter.smallRow (row w 5)))

def merged (w : ℕ) (b : Bool) (z : Col → ℤ) :=
  smallRows w b && decide (eleven (fun k => |z k|) ≤ 12*(2:ℤ)^28) &&
    Pair.forceInt (calculatedFast w b z) fun t => FaceMask.passed t (allUnits b)

theorem merged_ok {w b z} (ok : merged w b z = true)
    (d : Part) (hd : d.val ≤ 3 ∨ b = true) : allAt d z w := by
  simp only [merged,Pair.forceInt_eq,score_eq,eleven_eq,FaceEnum.sumF_spec,decide_eq_true_eq,
    Bool.and_eq_true_iff] at ok
  obtain ⟨⟨small,mag⟩,test⟩ := ok
  have passed : FaceControl.mask (bundle w b).len ((bundle w b).weight z) = true := by
    rw [FaceControl.mask,(units w b).2]
    exact test
  simp only [smallRows,Bool.and_eq_true_iff] at small
  obtain ⟨⟨⟨⟨z0,z1⟩,z2⟩,z3⟩,high⟩ := small
  have four := combine (combine (single_ok z0 mag) (single_ok z1 mag))
    (combine (single_ok z2 mag) (single_ok z3 mag))
  cases b
  · simp only [bundle, Bool.false_eq_true, if_false] at passed
    obtain ⟨⟨q0,q1⟩,q2,q3⟩ := four.finish passed
    fin_cases d
    · exact q0
    · exact q1
    · exact q2
    · exact q3
    · exact False.elim ((by decide : ¬ (4:Part).val ≤ 3) (hd.resolve_right (by decide)))
    · exact False.elim ((by decide : ¬ (5:Part).val ≤ 3) (hd.resolve_right (by decide)))
  · simp only [bundle, if_true] at passed
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true_iff] at high
    have six := combine four (combine (single_ok high.1 mag) (single_ok high.2 mag))
    obtain ⟨⟨⟨q0,q1⟩,q2,q3⟩,q4,q5⟩ := six.finish passed
    fin_cases d
    · exact q0
    · exact q1
    · exact q2
    · exact q3
    · exact q4
    · exact q5

#print axioms merged_ok
end
end T20.Rank.Bulk.Block
