import T20.Grid.CellN32X00
import T20.Grid.CellN32X01
import T20.Grid.CellN32X02
import T20.Grid.CellN32X03
import T20.Grid.CellN32X04
import T20.Grid.CellN32X05
import T20.Grid.CellN32X06
import T20.Grid.CellN32X07
import T20.Grid.CellN32X08
import T20.Grid.CellN32X09
import T20.Grid.CellN32X10
import T20.Grid.CellN32X11
import T20.Grid.CellN32X12
import T20.Grid.CellN32X13
import T20.Grid.CellN32X14
import T20.Grid.CellN32X15
import T20.Grid.CellN32X16
import T20.Grid.CellN32X17
import T20.Grid.CellN32X18
import T20.Grid.CellN32X19
import T20.Grid.CellN32X20
import T20.Grid.CellN32X21
import T20.Grid.CellN32X22
import T20.Grid.CellN32X23
import T20.Grid.CellN32X24
import T20.Grid.CellN32X25
import T20.Grid.CellN32X26
import T20.Grid.CellN32X27
import T20.Grid.CellN32X28
import T20.Grid.CellN32X29
import T20.Grid.CellN32X30
import T20.Grid.CellN32X31
namespace T20.FineCells
noncomputable def errorBank32 : Array Nat := #[CellN32X00.errors,CellN32X01.errors,CellN32X02.errors,CellN32X03.errors,CellN32X04.errors,CellN32X05.errors,CellN32X06.errors,CellN32X07.errors,CellN32X08.errors,CellN32X09.errors,CellN32X10.errors,CellN32X11.errors,CellN32X12.errors,CellN32X13.errors,CellN32X14.errors,CellN32X15.errors,CellN32X16.errors,CellN32X17.errors,CellN32X18.errors,CellN32X19.errors,CellN32X20.errors,CellN32X21.errors,CellN32X22.errors,CellN32X23.errors,CellN32X24.errors,CellN32X25.errors,CellN32X26.errors,CellN32X27.errors,CellN32X28.errors,CellN32X29.errors,CellN32X30.errors,CellN32X31.errors]
noncomputable def recipBank32 : Array Nat := #[CellN32X00.invs,CellN32X01.invs,CellN32X02.invs,CellN32X03.invs,CellN32X04.invs,CellN32X05.invs,CellN32X06.invs,CellN32X07.invs,CellN32X08.invs,CellN32X09.invs,CellN32X10.invs,CellN32X11.invs,CellN32X12.invs,CellN32X13.invs,CellN32X14.invs,CellN32X15.invs,CellN32X16.invs,CellN32X17.invs,CellN32X18.invs,CellN32X19.invs,CellN32X20.invs,CellN32X21.invs,CellN32X22.invs,CellN32X23.invs,CellN32X24.invs,CellN32X25.invs,CellN32X26.invs,CellN32X27.invs,CellN32X28.invs,CellN32X29.invs,CellN32X30.invs,CellN32X31.invs]
noncomputable def errs32 (i : Nat) := errorBank32[i]!
noncomputable def recips32 (i : Nat) := recipBank32[i]!
end T20.FineCells
