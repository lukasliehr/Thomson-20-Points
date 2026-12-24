import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import T20.DihedralData.N16X00
import T20.DihedralData.N16X01
import T20.DihedralData.N16X02
import T20.DihedralData.N16X03
import T20.DihedralData.N16X04
import T20.DihedralData.N16X05
import T20.DihedralData.N16X06
import T20.DihedralData.N16X07
import T20.DihedralData.N16X08
import T20.DihedralData.N16X09
import T20.DihedralData.N16X10
import T20.DihedralData.N16X11
import T20.DihedralData.N16X12
import T20.DihedralData.N16X13
import T20.DihedralData.N16X14
import T20.DihedralData.N16X15
import T20.DihedralData.N16X16
namespace T20.Dihedral.N16
noncomputable def nodes : Fin 17 → Nat := ![node00,node01,node02,node03,node04,node05,node06,node07,node08,node09,node10,node11,node12,node13,node14,node15,node16]
noncomputable def cells : Fin 16 → Nat := ![errs00,errs01,errs02,errs03,errs04,errs05,errs06,errs07,errs08,errs09,errs10,errs11,errs12,errs13,errs14,errs15]
theorem checked_corners (i : Fin 17) : Planes.nodes 4 i (nodes i) = true := by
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
theorem checked_cells (i : Fin 16) : Planes.plane 4 i (cells i) = true := by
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
end T20.Dihedral.N16
