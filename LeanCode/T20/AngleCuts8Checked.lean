import T20.AngleCuts8X0
import T20.AngleCuts8X1
import T20.AngleCuts8X2
import T20.AngleCuts8X3
import T20.AngleCuts8X4
import T20.AngleCuts8X5
import T20.AngleCuts8X6
import T20.AngleCuts8X7
namespace T20.AngleCells
theorem allCuts8 (i j k : C) : angularCuts i j k := by
  fin_cases i
  · exact cutSlab0 j k
  · exact cutSlab1 j k
  · exact cutSlab2 j k
  · exact cutSlab3 j k
  · exact cutSlab4 j k
  · exact cutSlab5 j k
  · exact cutSlab6 j k
  · exact cutSlab7 j k
#print axioms allCuts8
end T20.AngleCells
