import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import T20.DihedralData.N32X00
import T20.DihedralData.N32X01
import T20.DihedralData.N32X02
import T20.DihedralData.N32X03
import T20.DihedralData.N32X04
import T20.DihedralData.N32X05
import T20.DihedralData.N32X06
import T20.DihedralData.N32X07
import T20.DihedralData.N32X08
import T20.DihedralData.N32X09
import T20.DihedralData.N32X10
import T20.DihedralData.N32X11
import T20.DihedralData.N32X12
import T20.DihedralData.N32X13
import T20.DihedralData.N32X14
import T20.DihedralData.N32X15
import T20.DihedralData.N32X16
import T20.DihedralData.N32X17
import T20.DihedralData.N32X18
import T20.DihedralData.N32X19
import T20.DihedralData.N32X20
import T20.DihedralData.N32X21
import T20.DihedralData.N32X22
import T20.DihedralData.N32X23
import T20.DihedralData.N32X24
import T20.DihedralData.N32X25
import T20.DihedralData.N32X26
import T20.DihedralData.N32X27
import T20.DihedralData.N32X28
import T20.DihedralData.N32X29
import T20.DihedralData.N32X30
import T20.DihedralData.N32X31
import T20.DihedralData.N32X32
namespace T20.Dihedral.N32
noncomputable def nodes : Fin 33 → Nat := ![node00,node01,node02,node03,node04,node05,node06,node07,node08,node09,node10,node11,node12,node13,node14,node15,node16,node17,node18,node19,node20,node21,node22,node23,node24,node25,node26,node27,node28,node29,node30,node31,node32]
noncomputable def cells : Fin 32 → Nat := ![errs00,errs01,errs02,errs03,errs04,errs05,errs06,errs07,errs08,errs09,errs10,errs11,errs12,errs13,errs14,errs15,errs16,errs17,errs18,errs19,errs20,errs21,errs22,errs23,errs24,errs25,errs26,errs27,errs28,errs29,errs30,errs31]
theorem checked_corners (i : Fin 33) : Planes.nodes 8 i (nodes i) = true := by
  fin_cases i
  · exact corners00
  · exact corners01
  · exact corners02
  · exact corners03
  · exact corners04
  · exact corners05
  · exact corners06
  · exact corners07
  · exact corners08
  · exact corners09
  · exact corners10
  · exact corners11
  · exact corners12
  · exact corners13
  · exact corners14
  · exact corners15
  · exact corners16
  · exact corners17
  · exact corners18
  · exact corners19
  · exact corners20
  · exact corners21
  · exact corners22
  · exact corners23
  · exact corners24
  · exact corners25
  · exact corners26
  · exact corners27
  · exact corners28
  · exact corners29
  · exact corners30
  · exact corners31
  · exact corners32
theorem checked_cells (i : Fin 32) : Planes.plane 8 i (cells i) = true := by
  fin_cases i
  · exact cells00
  · exact cells01
  · exact cells02
  · exact cells03
  · exact cells04
  · exact cells05
  · exact cells06
  · exact cells07
  · exact cells08
  · exact cells09
  · exact cells10
  · exact cells11
  · exact cells12
  · exact cells13
  · exact cells14
  · exact cells15
  · exact cells16
  · exact cells17
  · exact cells18
  · exact cells19
  · exact cells20
  · exact cells21
  · exact cells22
  · exact cells23
  · exact cells24
  · exact cells25
  · exact cells26
  · exact cells27
  · exact cells28
  · exact cells29
  · exact cells30
  · exact cells31
end T20.Dihedral.N32
