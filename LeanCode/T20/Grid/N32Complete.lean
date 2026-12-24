import T20.Grid.N32X00Linked
import T20.Grid.N32X01Linked
import T20.Grid.N32X02Linked
import T20.Grid.N32X03Linked
import T20.Grid.N32X04Linked
import T20.Grid.N32X05Linked
import T20.Grid.N32X06Linked
import T20.Grid.N32X07Linked
import T20.Grid.N32X08Linked
import T20.Grid.N32X09Linked
import T20.Grid.N32X10Linked
import T20.Grid.N32X11Linked
import T20.Grid.N32X12Linked
import T20.Grid.N32X13Linked
import T20.Grid.N32X14Linked
import T20.Grid.N32X15Linked
import T20.Grid.N32X16Linked
import T20.Grid.N32X17Linked
import T20.Grid.N32X18Linked
import T20.Grid.N32X19Linked
import T20.Grid.N32X20Linked
import T20.Grid.N32X21Linked
import T20.Grid.N32X22Linked
import T20.Grid.N32X23Linked
import T20.Grid.N32X24Linked
import T20.Grid.N32X25Linked
import T20.Grid.N32X26Linked
import T20.Grid.N32X27Linked
import T20.Grid.N32X28Linked
import T20.Grid.N32X29Linked
import T20.Grid.N32X30Linked
import T20.Grid.N32X31Linked
import T20.Grid.N32X32Linked
import T20.Grid.Bank64Complete
import T20.GridAngleTransport
namespace T20.GridAngle
noncomputable def row32 (i : Fin 33) (j : ℕ) : ℕ := (![
N32X00.row,N32X01.row,N32X02.row,N32X03.row,N32X04.row,N32X05.row,N32X06.row,N32X07.row,N32X08.row,N32X09.row,N32X10.row,N32X11.row,N32X12.row,N32X13.row,N32X14.row,N32X15.row,N32X16.row,N32X17.row,N32X18.row,N32X19.row,N32X20.row,N32X21.row,N32X22.row,N32X23.row,N32X24.row,N32X25.row,N32X26.row,N32X27.row,N32X28.row,N32X29.row,N32X30.row,N32X31.row,N32X32.row] : Fin 33 → ℕ → ℕ) i j
theorem link32 (i j : Fin 33) : linkedRow bank64 8 2 i.val j.val (row32 i j.val)=true := by
  fin_cases i
  · exact N32X00.linkedAll j
  · exact N32X01.linkedAll j
  · exact N32X02.linkedAll j
  · exact N32X03.linkedAll j
  · exact N32X04.linkedAll j
  · exact N32X05.linkedAll j
  · exact N32X06.linkedAll j
  · exact N32X07.linkedAll j
  · exact N32X08.linkedAll j
  · exact N32X09.linkedAll j
  · exact N32X10.linkedAll j
  · exact N32X11.linkedAll j
  · exact N32X12.linkedAll j
  · exact N32X13.linkedAll j
  · exact N32X14.linkedAll j
  · exact N32X15.linkedAll j
  · exact N32X16.linkedAll j
  · exact N32X17.linkedAll j
  · exact N32X18.linkedAll j
  · exact N32X19.linkedAll j
  · exact N32X20.linkedAll j
  · exact N32X21.linkedAll j
  · exact N32X22.linkedAll j
  · exact N32X23.linkedAll j
  · exact N32X24.linkedAll j
  · exact N32X25.linkedAll j
  · exact N32X26.linkedAll j
  · exact N32X27.linkedAll j
  · exact N32X28.linkedAll j
  · exact N32X29.linkedAll j
  · exact N32X30.linkedAll j
  · exact N32X31.linkedAll j
  · exact N32X32.linkedAll j
set_option maxHeartbeats 2000000 in
theorem complete32 (i j k : Fin 33) : actualBounds 8 i.val j.val k.val (row32 i j.val) :=
  @fromLinked 8 2 bank64 row32 lift32 (fun _ => rfl) transported32 canonical64 link32 i j k
#print axioms complete32
end T20.GridAngle
