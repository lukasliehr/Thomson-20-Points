import T20.Grid.CellN16X00Complete
import T20.Grid.CellN16X01Complete
import T20.Grid.CellN16X02Complete
import T20.Grid.CellN16X03Complete
import T20.Grid.CellN16X04Complete
import T20.Grid.CellN16X05Complete
import T20.Grid.CellN16X06Complete
import T20.Grid.CellN16X07Complete
import T20.Grid.CellN16X08Complete
import T20.Grid.CellN16X09Complete
import T20.Grid.CellN16X10Complete
import T20.Grid.CellN16X11Complete
import T20.Grid.CellN16X12Complete
import T20.Grid.CellN16X13Complete
import T20.Grid.CellN16X14Complete
import T20.Grid.CellN16X15Complete
import T20.Grid.CellN16X16Complete
import T20.Grid.N16Complete
namespace T20.FineCells
noncomputable def errors16 : Fin 16 → ℕ := ![CellN16X00.errors,CellN16X01.errors,CellN16X02.errors,CellN16X03.errors,CellN16X04.errors,CellN16X05.errors,CellN16X06.errors,CellN16X07.errors,CellN16X08.errors,CellN16X09.errors,CellN16X10.errors,CellN16X11.errors,CellN16X12.errors,CellN16X13.errors,CellN16X14.errors,CellN16X15.errors]
noncomputable def inv16 : Fin 16 → ℕ := ![CellN16X00.invs,CellN16X01.invs,CellN16X02.invs,CellN16X03.invs,CellN16X04.invs,CellN16X05.invs,CellN16X06.invs,CellN16X07.invs,CellN16X08.invs,CellN16X09.invs,CellN16X10.invs,CellN16X11.invs,CellN16X12.invs,CellN16X13.invs,CellN16X14.invs,CellN16X15.invs]
theorem node16 (i j k : Fin 17) : supportNode 4 i.val j.val k.val (GridAngle.row16 i j.val) := by
  fin_cases i
  · exact CellN16X00.nodeAll j k
  · exact CellN16X01.nodeAll j k
  · exact CellN16X02.nodeAll j k
  · exact CellN16X03.nodeAll j k
  · exact CellN16X04.nodeAll j k
  · exact CellN16X05.nodeAll j k
  · exact CellN16X06.nodeAll j k
  · exact CellN16X07.nodeAll j k
  · exact CellN16X08.nodeAll j k
  · exact CellN16X09.nodeAll j k
  · exact CellN16X10.nodeAll j k
  · exact CellN16X11.nodeAll j k
  · exact CellN16X12.nodeAll j k
  · exact CellN16X13.nodeAll j k
  · exact CellN16X14.nodeAll j k
  · exact CellN16X15.nodeAll j k
  · exact CellN16X16.nodeAll j k
theorem cut16 (i j k : Fin 16) : angular 4 i.val j.val k.val (errors16 i) (inv16 i) := by
  fin_cases i
  · exact CellN16X00.cutAll j k
  · exact CellN16X01.cutAll j k
  · exact CellN16X02.cutAll j k
  · exact CellN16X03.cutAll j k
  · exact CellN16X04.cutAll j k
  · exact CellN16X05.cutAll j k
  · exact CellN16X06.cutAll j k
  · exact CellN16X07.cutAll j k
  · exact CellN16X08.cutAll j k
  · exact CellN16X09.cutAll j k
  · exact CellN16X10.cutAll j k
  · exact CellN16X11.cutAll j k
  · exact CellN16X12.cutAll j k
  · exact CellN16X13.cutAll j k
  · exact CellN16X14.cutAll j k
  · exact CellN16X15.cutAll j k
theorem cell16 (i j k : Fin 16) : supportCell 4 i.val j.val k.val (errors16 i) := by
  fin_cases i
  · exact CellN16X00.cellAll j k
  · exact CellN16X01.cellAll j k
  · exact CellN16X02.cellAll j k
  · exact CellN16X03.cellAll j k
  · exact CellN16X04.cellAll j k
  · exact CellN16X05.cellAll j k
  · exact CellN16X06.cellAll j k
  · exact CellN16X07.cellAll j k
  · exact CellN16X08.cellAll j k
  · exact CellN16X09.cellAll j k
  · exact CellN16X10.cellAll j k
  · exact CellN16X11.cellAll j k
  · exact CellN16X12.cellAll j k
  · exact CellN16X13.cellAll j k
  · exact CellN16X14.cellAll j k
  · exact CellN16X15.cellAll j k
#print axioms cut16
#print axioms cell16
end T20.FineCells
