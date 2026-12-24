import T20.Grid.N32Complete
import T20.Grid.CellN32X00Sorted
import T20.Grid.CellN32X00Matched
import T20.Grid.CellN32X00Nodes
import T20.Grid.CellN32X01Sorted
import T20.Grid.CellN32X01Matched
import T20.Grid.CellN32X01Nodes
import T20.Grid.CellN32X02Sorted
import T20.Grid.CellN32X02Matched
import T20.Grid.CellN32X02Nodes
import T20.Grid.CellN32X03Sorted
import T20.Grid.CellN32X03Matched
import T20.Grid.CellN32X03Nodes
import T20.Grid.CellN32X04Sorted
import T20.Grid.CellN32X04Matched
import T20.Grid.CellN32X04Nodes
import T20.Grid.CellN32X05Sorted
import T20.Grid.CellN32X05Matched
import T20.Grid.CellN32X05Nodes
import T20.Grid.CellN32X06Sorted
import T20.Grid.CellN32X06Matched
import T20.Grid.CellN32X06Nodes
import T20.Grid.CellN32X07Sorted
import T20.Grid.CellN32X07Matched
import T20.Grid.CellN32X07Nodes
import T20.Grid.CellN32X08Sorted
import T20.Grid.CellN32X08Matched
import T20.Grid.CellN32X08Nodes
import T20.Grid.CellN32X09Sorted
import T20.Grid.CellN32X09Matched
import T20.Grid.CellN32X09Nodes
import T20.Grid.CellN32X10Sorted
import T20.Grid.CellN32X10Matched
import T20.Grid.CellN32X10Nodes
import T20.Grid.CellN32X11Sorted
import T20.Grid.CellN32X11Matched
import T20.Grid.CellN32X11Nodes
import T20.Grid.CellN32X12Sorted
import T20.Grid.CellN32X12Matched
import T20.Grid.CellN32X12Nodes
import T20.Grid.CellN32X13Sorted
import T20.Grid.CellN32X13Matched
import T20.Grid.CellN32X13Nodes
import T20.Grid.CellN32X14Sorted
import T20.Grid.CellN32X14Matched
import T20.Grid.CellN32X14Nodes
import T20.Grid.CellN32X15Sorted
import T20.Grid.CellN32X15Matched
import T20.Grid.CellN32X15Nodes
import T20.Grid.CellN32X16Sorted
import T20.Grid.CellN32X16Matched
import T20.Grid.CellN32X16Nodes
import T20.Grid.CellN32X17Sorted
import T20.Grid.CellN32X17Matched
import T20.Grid.CellN32X17Nodes
import T20.Grid.CellN32X18Sorted
import T20.Grid.CellN32X18Matched
import T20.Grid.CellN32X18Nodes
import T20.Grid.CellN32X19Sorted
import T20.Grid.CellN32X19Matched
import T20.Grid.CellN32X19Nodes
import T20.Grid.CellN32X20Sorted
import T20.Grid.CellN32X20Matched
import T20.Grid.CellN32X20Nodes
import T20.Grid.CellN32X21Sorted
import T20.Grid.CellN32X21Matched
import T20.Grid.CellN32X21Nodes
import T20.Grid.CellN32X22Sorted
import T20.Grid.CellN32X22Matched
import T20.Grid.CellN32X22Nodes
import T20.Grid.CellN32X23Sorted
import T20.Grid.CellN32X23Matched
import T20.Grid.CellN32X23Nodes
import T20.Grid.CellN32X24Sorted
import T20.Grid.CellN32X24Matched
import T20.Grid.CellN32X24Nodes
import T20.Grid.CellN32X25Sorted
import T20.Grid.CellN32X25Matched
import T20.Grid.CellN32X25Nodes
import T20.Grid.CellN32X26Sorted
import T20.Grid.CellN32X26Matched
import T20.Grid.CellN32X26Nodes
import T20.Grid.CellN32X27Sorted
import T20.Grid.CellN32X27Matched
import T20.Grid.CellN32X27Nodes
import T20.Grid.CellN32X28Sorted
import T20.Grid.CellN32X28Matched
import T20.Grid.CellN32X28Nodes
import T20.Grid.CellN32X29Sorted
import T20.Grid.CellN32X29Matched
import T20.Grid.CellN32X29Nodes
import T20.Grid.CellN32X30Sorted
import T20.Grid.CellN32X30Matched
import T20.Grid.CellN32X30Nodes
import T20.Grid.CellN32X31Sorted
import T20.Grid.CellN32X31Matched
import T20.Grid.CellN32X31Nodes
import T20.Grid.CellN32X32Nodes
namespace T20.FineCells
theorem cut32 (i j k : Fin 32) : angular 8 i.val j.val k.val (errs32 i.val) (recips32 i.val) := by
  let P := fun (i j k : Fin 32) => angular 8 i.val j.val k.val (errs32 i.val) (recips32 i.val)
  have sorted (i j k : Fin 32) (ij : i≤j) (jk : j≤k) : P i j k := by
    fin_cases i
    · exact CellN32X00.sortedSlice j k ij jk
    · exact CellN32X01.sortedSlice j k ij jk
    · exact CellN32X02.sortedSlice j k ij jk
    · exact CellN32X03.sortedSlice j k ij jk
    · exact CellN32X04.sortedSlice j k ij jk
    · exact CellN32X05.sortedSlice j k ij jk
    · exact CellN32X06.sortedSlice j k ij jk
    · exact CellN32X07.sortedSlice j k ij jk
    · exact CellN32X08.sortedSlice j k ij jk
    · exact CellN32X09.sortedSlice j k ij jk
    · exact CellN32X10.sortedSlice j k ij jk
    · exact CellN32X11.sortedSlice j k ij jk
    · exact CellN32X12.sortedSlice j k ij jk
    · exact CellN32X13.sortedSlice j k ij jk
    · exact CellN32X14.sortedSlice j k ij jk
    · exact CellN32X15.sortedSlice j k ij jk
    · exact CellN32X16.sortedSlice j k ij jk
    · exact CellN32X17.sortedSlice j k ij jk
    · exact CellN32X18.sortedSlice j k ij jk
    · exact CellN32X19.sortedSlice j k ij jk
    · exact CellN32X20.sortedSlice j k ij jk
    · exact CellN32X21.sortedSlice j k ij jk
    · exact CellN32X22.sortedSlice j k ij jk
    · exact CellN32X23.sortedSlice j k ij jk
    · exact CellN32X24.sortedSlice j k ij jk
    · exact CellN32X25.sortedSlice j k ij jk
    · exact CellN32X26.sortedSlice j k ij jk
    · exact CellN32X27.sortedSlice j k ij jk
    · exact CellN32X28.sortedSlice j k ij jk
    · exact CellN32X29.sortedSlice j k ij jk
    · exact CellN32X30.sortedSlice j k ij jk
    · exact CellN32X31.sortedSlice j k ij jk
  have fields (i j k : Fin 32) : sameFields 8 j.val k.val (errs32 i.val) (recips32 i.val) k.val i.val (errs32 j.val) (recips32 j.val) nextAxis ∧ sameFields 8 j.val k.val (errs32 i.val) (recips32 i.val) k.val j.val (errs32 i.val) (recips32 i.val) flipAxis := by
    fin_cases i
    · exact CellN32X00.matchingSlice j k
    · exact CellN32X01.matchingSlice j k
    · exact CellN32X02.matchingSlice j k
    · exact CellN32X03.matchingSlice j k
    · exact CellN32X04.matchingSlice j k
    · exact CellN32X05.matchingSlice j k
    · exact CellN32X06.matchingSlice j k
    · exact CellN32X07.matchingSlice j k
    · exact CellN32X08.matchingSlice j k
    · exact CellN32X09.matchingSlice j k
    · exact CellN32X10.matchingSlice j k
    · exact CellN32X11.matchingSlice j k
    · exact CellN32X12.matchingSlice j k
    · exact CellN32X13.matchingSlice j k
    · exact CellN32X14.matchingSlice j k
    · exact CellN32X15.matchingSlice j k
    · exact CellN32X16.matchingSlice j k
    · exact CellN32X17.matchingSlice j k
    · exact CellN32X18.matchingSlice j k
    · exact CellN32X19.matchingSlice j k
    · exact CellN32X20.matchingSlice j k
    · exact CellN32X21.matchingSlice j k
    · exact CellN32X22.matchingSlice j k
    · exact CellN32X23.matchingSlice j k
    · exact CellN32X24.matchingSlice j k
    · exact CellN32X25.matchingSlice j k
    · exact CellN32X26.matchingSlice j k
    · exact CellN32X27.matchingSlice j k
    · exact CellN32X28.matchingSlice j k
    · exact CellN32X29.matchingSlice j k
    · exact CellN32X30.matchingSlice j k
    · exact CellN32X31.matchingSlice j k
  exact sorted_cover P sorted (fun i j k h => rotate_cut h (fields i j k).1) (fun i j k h => flip_cut h (fields i j k).2) i j k
theorem cell32 (i j k : Fin 32) : supportCell 8 i.val j.val k.val (errs32 i.val) := by
  fin_cases i
  · exact CellN32X00.supportSlice j k
  · exact CellN32X01.supportSlice j k
  · exact CellN32X02.supportSlice j k
  · exact CellN32X03.supportSlice j k
  · exact CellN32X04.supportSlice j k
  · exact CellN32X05.supportSlice j k
  · exact CellN32X06.supportSlice j k
  · exact CellN32X07.supportSlice j k
  · exact CellN32X08.supportSlice j k
  · exact CellN32X09.supportSlice j k
  · exact CellN32X10.supportSlice j k
  · exact CellN32X11.supportSlice j k
  · exact CellN32X12.supportSlice j k
  · exact CellN32X13.supportSlice j k
  · exact CellN32X14.supportSlice j k
  · exact CellN32X15.supportSlice j k
  · exact CellN32X16.supportSlice j k
  · exact CellN32X17.supportSlice j k
  · exact CellN32X18.supportSlice j k
  · exact CellN32X19.supportSlice j k
  · exact CellN32X20.supportSlice j k
  · exact CellN32X21.supportSlice j k
  · exact CellN32X22.supportSlice j k
  · exact CellN32X23.supportSlice j k
  · exact CellN32X24.supportSlice j k
  · exact CellN32X25.supportSlice j k
  · exact CellN32X26.supportSlice j k
  · exact CellN32X27.supportSlice j k
  · exact CellN32X28.supportSlice j k
  · exact CellN32X29.supportSlice j k
  · exact CellN32X30.supportSlice j k
  · exact CellN32X31.supportSlice j k
theorem node32 (i j k : Fin 33) : supportNode 8 i.val j.val k.val (GridAngle.row32 i j.val) := by
  fin_cases i
  · exact CellN32X00.supportNodes j k
  · exact CellN32X01.supportNodes j k
  · exact CellN32X02.supportNodes j k
  · exact CellN32X03.supportNodes j k
  · exact CellN32X04.supportNodes j k
  · exact CellN32X05.supportNodes j k
  · exact CellN32X06.supportNodes j k
  · exact CellN32X07.supportNodes j k
  · exact CellN32X08.supportNodes j k
  · exact CellN32X09.supportNodes j k
  · exact CellN32X10.supportNodes j k
  · exact CellN32X11.supportNodes j k
  · exact CellN32X12.supportNodes j k
  · exact CellN32X13.supportNodes j k
  · exact CellN32X14.supportNodes j k
  · exact CellN32X15.supportNodes j k
  · exact CellN32X16.supportNodes j k
  · exact CellN32X17.supportNodes j k
  · exact CellN32X18.supportNodes j k
  · exact CellN32X19.supportNodes j k
  · exact CellN32X20.supportNodes j k
  · exact CellN32X21.supportNodes j k
  · exact CellN32X22.supportNodes j k
  · exact CellN32X23.supportNodes j k
  · exact CellN32X24.supportNodes j k
  · exact CellN32X25.supportNodes j k
  · exact CellN32X26.supportNodes j k
  · exact CellN32X27.supportNodes j k
  · exact CellN32X28.supportNodes j k
  · exact CellN32X29.supportNodes j k
  · exact CellN32X30.supportNodes j k
  · exact CellN32X31.supportNodes j k
  · exact CellN32X32.supportNodes j k
#print axioms cut32
#print axioms cell32
end T20.FineCells
