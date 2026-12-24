import T20.Grid.N16X00Complete
import T20.Grid.N16X01Complete
import T20.Grid.N16X02Complete
import T20.Grid.N16X03Complete
import T20.Grid.N16X04Complete
import T20.Grid.N16X05Complete
import T20.Grid.N16X06Complete
import T20.Grid.N16X07Complete
import T20.Grid.N16X08Complete
import T20.Grid.N16X09Complete
import T20.Grid.N16X10Complete
import T20.Grid.N16X11Complete
import T20.Grid.N16X12Complete
import T20.Grid.N16X13Complete
import T20.Grid.N16X14Complete
import T20.Grid.N16X15Complete
import T20.Grid.N16X16Complete
namespace T20.GridAngle
noncomputable def row16 (i : Fin 17) (j : ℕ) : ℕ := (![N16X00.row,N16X01.row,N16X02.row,N16X03.row,N16X04.row,N16X05.row,N16X06.row,N16X07.row,N16X08.row,N16X09.row,N16X10.row,N16X11.row,N16X12.row,N16X13.row,N16X14.row,N16X15.row,N16X16.row] : Fin 17 → ℕ → ℕ) i j
theorem complete16 (i j k : Fin 17) : actualBounds 4 i.val j.val k.val (row16 i j.val) := by
  fin_cases i
  · exact N16X00.slice j k
  · exact N16X01.slice j k
  · exact N16X02.slice j k
  · exact N16X03.slice j k
  · exact N16X04.slice j k
  · exact N16X05.slice j k
  · exact N16X06.slice j k
  · exact N16X07.slice j k
  · exact N16X08.slice j k
  · exact N16X09.slice j k
  · exact N16X10.slice j k
  · exact N16X11.slice j k
  · exact N16X12.slice j k
  · exact N16X13.slice j k
  · exact N16X14.slice j k
  · exact N16X15.slice j k
  · exact N16X16.slice j k
#print axioms complete16
end T20.GridAngle
