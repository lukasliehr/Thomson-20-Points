import T20.Grid.N64X00Linked
import T20.Grid.N64X01Linked
import T20.Grid.N64X02Linked
import T20.Grid.N64X03Linked
import T20.Grid.N64X04Linked
import T20.Grid.N64X05Linked
import T20.Grid.N64X06Linked
import T20.Grid.N64X07Linked
import T20.Grid.N64X08Linked
import T20.Grid.N64X09Linked
import T20.Grid.N64X10Linked
import T20.Grid.N64X11Linked
import T20.Grid.N64X12Linked
import T20.Grid.N64X13Linked
import T20.Grid.N64X14Linked
import T20.Grid.N64X15Linked
import T20.Grid.N64X16Linked
import T20.Grid.N64X17Linked
import T20.Grid.N64X18Linked
import T20.Grid.N64X19Linked
import T20.Grid.N64X20Linked
import T20.Grid.N64X21Linked
import T20.Grid.N64X22Linked
import T20.Grid.N64X23Linked
import T20.Grid.N64X24Linked
import T20.Grid.N64X25Linked
import T20.Grid.N64X26Linked
import T20.Grid.N64X27Linked
import T20.Grid.N64X28Linked
import T20.Grid.N64X29Linked
import T20.Grid.N64X30Linked
import T20.Grid.N64X31Linked
import T20.Grid.N64X32Linked
import T20.Grid.N64X33Linked
import T20.Grid.N64X34Linked
import T20.Grid.N64X35Linked
import T20.Grid.N64X36Linked
import T20.Grid.N64X37Linked
import T20.Grid.N64X38Linked
import T20.Grid.N64X39Linked
import T20.Grid.N64X40Linked
import T20.Grid.N64X41Linked
import T20.Grid.N64X42Linked
import T20.Grid.N64X43Linked
import T20.Grid.N64X44Linked
import T20.Grid.N64X45Linked
import T20.Grid.N64X46Linked
import T20.Grid.N64X47Linked
import T20.Grid.N64X48Linked
import T20.Grid.N64X49Linked
import T20.Grid.N64X50Linked
import T20.Grid.N64X51Linked
import T20.Grid.N64X52Linked
import T20.Grid.N64X53Linked
import T20.Grid.N64X54Linked
import T20.Grid.N64X55Linked
import T20.Grid.N64X56Linked
import T20.Grid.N64X57Linked
import T20.Grid.N64X58Linked
import T20.Grid.N64X59Linked
import T20.Grid.N64X60Linked
import T20.Grid.N64X61Linked
import T20.Grid.N64X62Linked
import T20.Grid.N64X63Linked
import T20.Grid.N64X64Linked
import T20.Grid.Bank64Complete
import T20.GridAngleTransport
namespace T20.GridAngle
noncomputable def row64 (i : Fin 65) (j : ℕ) : ℕ := (![
N64X00.row,N64X01.row,N64X02.row,N64X03.row,N64X04.row,N64X05.row,N64X06.row,N64X07.row,N64X08.row,N64X09.row,N64X10.row,N64X11.row,N64X12.row,N64X13.row,N64X14.row,N64X15.row,N64X16.row,N64X17.row,N64X18.row,N64X19.row,N64X20.row,N64X21.row,N64X22.row,N64X23.row,N64X24.row,N64X25.row,N64X26.row,N64X27.row,N64X28.row,N64X29.row,N64X30.row,N64X31.row,N64X32.row,N64X33.row,N64X34.row,N64X35.row,N64X36.row,N64X37.row,N64X38.row,N64X39.row,N64X40.row,N64X41.row,N64X42.row,N64X43.row,N64X44.row,N64X45.row,N64X46.row,N64X47.row,N64X48.row,N64X49.row,N64X50.row,N64X51.row,N64X52.row,N64X53.row,N64X54.row,N64X55.row,N64X56.row,N64X57.row,N64X58.row,N64X59.row,N64X60.row,N64X61.row,N64X62.row,N64X63.row,N64X64.row] : Fin 65 → ℕ → ℕ) i j
theorem link64 (i j : Fin 65) : linkedRow bank64 16 1 i.val j.val (row64 i j.val)=true := by
  fin_cases i
  · exact N64X00.linkedAll j
  · exact N64X01.linkedAll j
  · exact N64X02.linkedAll j
  · exact N64X03.linkedAll j
  · exact N64X04.linkedAll j
  · exact N64X05.linkedAll j
  · exact N64X06.linkedAll j
  · exact N64X07.linkedAll j
  · exact N64X08.linkedAll j
  · exact N64X09.linkedAll j
  · exact N64X10.linkedAll j
  · exact N64X11.linkedAll j
  · exact N64X12.linkedAll j
  · exact N64X13.linkedAll j
  · exact N64X14.linkedAll j
  · exact N64X15.linkedAll j
  · exact N64X16.linkedAll j
  · exact N64X17.linkedAll j
  · exact N64X18.linkedAll j
  · exact N64X19.linkedAll j
  · exact N64X20.linkedAll j
  · exact N64X21.linkedAll j
  · exact N64X22.linkedAll j
  · exact N64X23.linkedAll j
  · exact N64X24.linkedAll j
  · exact N64X25.linkedAll j
  · exact N64X26.linkedAll j
  · exact N64X27.linkedAll j
  · exact N64X28.linkedAll j
  · exact N64X29.linkedAll j
  · exact N64X30.linkedAll j
  · exact N64X31.linkedAll j
  · exact N64X32.linkedAll j
  · exact N64X33.linkedAll j
  · exact N64X34.linkedAll j
  · exact N64X35.linkedAll j
  · exact N64X36.linkedAll j
  · exact N64X37.linkedAll j
  · exact N64X38.linkedAll j
  · exact N64X39.linkedAll j
  · exact N64X40.linkedAll j
  · exact N64X41.linkedAll j
  · exact N64X42.linkedAll j
  · exact N64X43.linkedAll j
  · exact N64X44.linkedAll j
  · exact N64X45.linkedAll j
  · exact N64X46.linkedAll j
  · exact N64X47.linkedAll j
  · exact N64X48.linkedAll j
  · exact N64X49.linkedAll j
  · exact N64X50.linkedAll j
  · exact N64X51.linkedAll j
  · exact N64X52.linkedAll j
  · exact N64X53.linkedAll j
  · exact N64X54.linkedAll j
  · exact N64X55.linkedAll j
  · exact N64X56.linkedAll j
  · exact N64X57.linkedAll j
  · exact N64X58.linkedAll j
  · exact N64X59.linkedAll j
  · exact N64X60.linkedAll j
  · exact N64X61.linkedAll j
  · exact N64X62.linkedAll j
  · exact N64X63.linkedAll j
  · exact N64X64.linkedAll j
set_option maxHeartbeats 2000000 in
theorem complete64 (i j k : Fin 65) : actualBounds 16 i.val j.val k.val (row64 i j.val) :=
  @fromLinked 16 1 bank64 row64 id (fun i => (Nat.one_mul i.val).symm) (fun _ _ _ => rfl) canonical64 link64 i j k
#print axioms complete64
end T20.GridAngle
