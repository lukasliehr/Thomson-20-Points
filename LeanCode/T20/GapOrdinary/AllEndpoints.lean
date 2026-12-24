import T20.GapOrdinary.InnerTree0Complete
import T20.GapOrdinary.InnerTree1Complete
import T20.GapOrdinary.InnerTree2Complete
import T20.GapOrdinary.InnerTree3Complete
import T20.GapOrdinary.InnerTree4Complete
import T20.GapOrdinary.InnerTree5Complete
import T20.GapOrdinary.InnerTree6Complete
import T20.GapOrdinary.InnerTree7Complete

namespace T20.GapOrdinary

theorem ordinary_all : ∀ i : Fin 8, Gap.Ordinary (Gap.row i) := by
  intro i
  fin_cases i
  · exact Inner0.ordinary
  · exact Inner1.ordinary
  · exact Inner2.ordinary
  · exact Inner3.ordinary
  · exact Inner4.ordinary
  · exact Inner5.ordinary
  · exact Inner6.ordinary
  · exact Inner7.ordinary

#print axioms ordinary_all
end T20.GapOrdinary
