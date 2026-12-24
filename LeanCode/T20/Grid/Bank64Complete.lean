import T20.Grid.Bank64
import T20.Grid.Bank64X00Complete
import T20.Grid.Bank64X01Complete
import T20.Grid.Bank64X02Complete
import T20.Grid.Bank64X03Complete
import T20.Grid.Bank64X04Complete
import T20.Grid.Bank64X05Complete
import T20.Grid.Bank64X06Complete
import T20.Grid.Bank64X07Complete
import T20.Grid.Bank64X08Complete
import T20.Grid.Bank64X09Complete
import T20.Grid.Bank64X10Complete
import T20.Grid.Bank64X11Complete
import T20.Grid.Bank64X12Complete
import T20.Grid.Bank64X13Complete
import T20.Grid.Bank64X14Complete
import T20.Grid.Bank64X15Complete
import T20.Grid.Bank64X16Complete
import T20.Grid.Bank64X17Complete
import T20.Grid.Bank64X18Complete
import T20.Grid.Bank64X19Complete
import T20.Grid.Bank64X20Complete
import T20.Grid.Bank64X21Complete
import T20.Grid.Bank64X22Complete
import T20.Grid.Bank64X23Complete
import T20.Grid.Bank64X24Complete
import T20.Grid.Bank64X25Complete
import T20.Grid.Bank64X26Complete
import T20.Grid.Bank64X27Complete
import T20.Grid.Bank64X28Complete
import T20.Grid.Bank64X29Complete
import T20.Grid.Bank64X30Complete
import T20.Grid.Bank64X31Complete
import T20.Grid.Bank64X32Complete
import T20.Grid.Bank64X33Complete
import T20.Grid.Bank64X34Complete
import T20.Grid.Bank64X35Complete
import T20.Grid.Bank64X36Complete
import T20.Grid.Bank64X37Complete
import T20.Grid.Bank64X38Complete
import T20.Grid.Bank64X39Complete
import T20.Grid.Bank64X40Complete
import T20.Grid.Bank64X41Complete
import T20.Grid.Bank64X42Complete
import T20.Grid.Bank64X43Complete
import T20.Grid.Bank64X44Complete
import T20.Grid.Bank64X45Complete
import T20.Grid.Bank64X46Complete
import T20.Grid.Bank64X47Complete
import T20.Grid.Bank64X48Complete
import T20.Grid.Bank64X49Complete
import T20.Grid.Bank64X50Complete
import T20.Grid.Bank64X51Complete
import T20.Grid.Bank64X52Complete
import T20.Grid.Bank64X53Complete
import T20.Grid.Bank64X54Complete
import T20.Grid.Bank64X55Complete
import T20.Grid.Bank64X56Complete
import T20.Grid.Bank64X57Complete
import T20.Grid.Bank64X58Complete
import T20.Grid.Bank64X59Complete
import T20.Grid.Bank64X60Complete
import T20.Grid.Bank64X61Complete
import T20.Grid.Bank64X62Complete
import T20.Grid.Bank64X63Complete
import T20.Grid.Bank64X64Complete
namespace T20.GridAngle
theorem banks64_checked (i j : Fin 65) : orderedRow 16 i.val j.val (bank64 i.val j.val)=true := by
  fin_cases i
  · exact Bank64X00.allRows j
  · exact Bank64X01.allRows j
  · exact Bank64X02.allRows j
  · exact Bank64X03.allRows j
  · exact Bank64X04.allRows j
  · exact Bank64X05.allRows j
  · exact Bank64X06.allRows j
  · exact Bank64X07.allRows j
  · exact Bank64X08.allRows j
  · exact Bank64X09.allRows j
  · exact Bank64X10.allRows j
  · exact Bank64X11.allRows j
  · exact Bank64X12.allRows j
  · exact Bank64X13.allRows j
  · exact Bank64X14.allRows j
  · exact Bank64X15.allRows j
  · exact Bank64X16.allRows j
  · exact Bank64X17.allRows j
  · exact Bank64X18.allRows j
  · exact Bank64X19.allRows j
  · exact Bank64X20.allRows j
  · exact Bank64X21.allRows j
  · exact Bank64X22.allRows j
  · exact Bank64X23.allRows j
  · exact Bank64X24.allRows j
  · exact Bank64X25.allRows j
  · exact Bank64X26.allRows j
  · exact Bank64X27.allRows j
  · exact Bank64X28.allRows j
  · exact Bank64X29.allRows j
  · exact Bank64X30.allRows j
  · exact Bank64X31.allRows j
  · exact Bank64X32.allRows j
  · exact Bank64X33.allRows j
  · exact Bank64X34.allRows j
  · exact Bank64X35.allRows j
  · exact Bank64X36.allRows j
  · exact Bank64X37.allRows j
  · exact Bank64X38.allRows j
  · exact Bank64X39.allRows j
  · exact Bank64X40.allRows j
  · exact Bank64X41.allRows j
  · exact Bank64X42.allRows j
  · exact Bank64X43.allRows j
  · exact Bank64X44.allRows j
  · exact Bank64X45.allRows j
  · exact Bank64X46.allRows j
  · exact Bank64X47.allRows j
  · exact Bank64X48.allRows j
  · exact Bank64X49.allRows j
  · exact Bank64X50.allRows j
  · exact Bank64X51.allRows j
  · exact Bank64X52.allRows j
  · exact Bank64X53.allRows j
  · exact Bank64X54.allRows j
  · exact Bank64X55.allRows j
  · exact Bank64X56.allRows j
  · exact Bank64X57.allRows j
  · exact Bank64X58.allRows j
  · exact Bank64X59.allRows j
  · exact Bank64X60.allRows j
  · exact Bank64X61.allRows j
  · exact Bank64X62.allRows j
  · exact Bank64X63.allRows j
  · exact Bank64X64.allRows j
theorem canonical64 (i j k : Fin 65) : Bound (canonical bank64 i.val j.val k.val) (physical 16 i.val j.val k.val) := @fromCanonical 16 bank64 banks64_checked i j k
#print axioms canonical64
end T20.GridAngle
