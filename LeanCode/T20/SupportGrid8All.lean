import T20.SupportGrid8_0
import T20.SupportGrid8_1
import T20.SupportGrid8_2
import T20.SupportGrid8_3
import T20.SupportGrid8_4
import T20.SupportGrid8_5
import T20.SupportGrid8_6
import T20.SupportGrid8_7
import T20.SupportGrid8_8
namespace T20.Support8
theorem nodes (i j k : Node) : nodePass i j k := by
  fin_cases i
  · exact nodeSlice0 j k
  · exact nodeSlice1 j k
  · exact nodeSlice2 j k
  · exact nodeSlice3 j k
  · exact nodeSlice4 j k
  · exact nodeSlice5 j k
  · exact nodeSlice6 j k
  · exact nodeSlice7 j k
  · exact nodeSlice8 j k
theorem cells (i j k : C) : cellPass i j k := by
  fin_cases i
  · exact cellSlice0 j k
  · exact cellSlice1 j k
  · exact cellSlice2 j k
  · exact cellSlice3 j k
  · exact cellSlice4 j k
  · exact cellSlice5 j k
  · exact cellSlice6 j k
  · exact cellSlice7 j k
#print axioms nodes
#print axioms cells
end T20.Support8
