import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import T20.DihedralData.N64X00
import T20.DihedralData.N64X01
import T20.DihedralData.N64X02
import T20.DihedralData.N64X03
import T20.DihedralData.N64X04
import T20.DihedralData.N64X05
import T20.DihedralData.N64X06
import T20.DihedralData.N64X07
import T20.DihedralData.N64X08
import T20.DihedralData.N64X09
import T20.DihedralData.N64X10
import T20.DihedralData.N64X11
import T20.DihedralData.N64X12
import T20.DihedralData.N64X13
import T20.DihedralData.N64X14
import T20.DihedralData.N64X15
import T20.DihedralData.N64X16
import T20.DihedralData.N64X17
import T20.DihedralData.N64X18
import T20.DihedralData.N64X19
import T20.DihedralData.N64X20
import T20.DihedralData.N64X21
import T20.DihedralData.N64X22
import T20.DihedralData.N64X23
import T20.DihedralData.N64X24
import T20.DihedralData.N64X25
import T20.DihedralData.N64X26
import T20.DihedralData.N64X27
import T20.DihedralData.N64X28
import T20.DihedralData.N64X29
import T20.DihedralData.N64X30
import T20.DihedralData.N64X31
import T20.DihedralData.N64X32
import T20.DihedralData.N64X33
import T20.DihedralData.N64X34
import T20.DihedralData.N64X35
import T20.DihedralData.N64X36
import T20.DihedralData.N64X37
import T20.DihedralData.N64X38
import T20.DihedralData.N64X39
import T20.DihedralData.N64X40
import T20.DihedralData.N64X41
import T20.DihedralData.N64X42
import T20.DihedralData.N64X43
import T20.DihedralData.N64X44
import T20.DihedralData.N64X45
import T20.DihedralData.N64X46
import T20.DihedralData.N64X47
import T20.DihedralData.N64X48
import T20.DihedralData.N64X49
import T20.DihedralData.N64X50
import T20.DihedralData.N64X51
import T20.DihedralData.N64X52
import T20.DihedralData.N64X53
import T20.DihedralData.N64X54
import T20.DihedralData.N64X55
import T20.DihedralData.N64X56
import T20.DihedralData.N64X57
import T20.DihedralData.N64X58
import T20.DihedralData.N64X59
import T20.DihedralData.N64X60
import T20.DihedralData.N64X61
import T20.DihedralData.N64X62
import T20.DihedralData.N64X63
import T20.DihedralData.N64X64
namespace T20.Dihedral.N64
noncomputable def nodes : Fin 65 → Nat := ![node00,node01,node02,node03,node04,node05,node06,node07,node08,node09,node10,node11,node12,node13,node14,node15,node16,node17,node18,node19,node20,node21,node22,node23,node24,node25,node26,node27,node28,node29,node30,node31,node32,node33,node34,node35,node36,node37,node38,node39,node40,node41,node42,node43,node44,node45,node46,node47,node48,node49,node50,node51,node52,node53,node54,node55,node56,node57,node58,node59,node60,node61,node62,node63,node64]
noncomputable def cells : Fin 64 → Nat := ![errs00,errs01,errs02,errs03,errs04,errs05,errs06,errs07,errs08,errs09,errs10,errs11,errs12,errs13,errs14,errs15,errs16,errs17,errs18,errs19,errs20,errs21,errs22,errs23,errs24,errs25,errs26,errs27,errs28,errs29,errs30,errs31,errs32,errs33,errs34,errs35,errs36,errs37,errs38,errs39,errs40,errs41,errs42,errs43,errs44,errs45,errs46,errs47,errs48,errs49,errs50,errs51,errs52,errs53,errs54,errs55,errs56,errs57,errs58,errs59,errs60,errs61,errs62,errs63]
theorem checked_corners (i : Fin 65) : Planes.nodes 16 i (nodes i) = true := by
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
  · exact corners33
  · exact corners34
  · exact corners35
  · exact corners36
  · exact corners37
  · exact corners38
  · exact corners39
  · exact corners40
  · exact corners41
  · exact corners42
  · exact corners43
  · exact corners44
  · exact corners45
  · exact corners46
  · exact corners47
  · exact corners48
  · exact corners49
  · exact corners50
  · exact corners51
  · exact corners52
  · exact corners53
  · exact corners54
  · exact corners55
  · exact corners56
  · exact corners57
  · exact corners58
  · exact corners59
  · exact corners60
  · exact corners61
  · exact corners62
  · exact corners63
  · exact corners64
theorem checked_cells (i : Fin 64) : Planes.plane 16 i (cells i) = true := by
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
  · exact cells32
  · exact cells33
  · exact cells34
  · exact cells35
  · exact cells36
  · exact cells37
  · exact cells38
  · exact cells39
  · exact cells40
  · exact cells41
  · exact cells42
  · exact cells43
  · exact cells44
  · exact cells45
  · exact cells46
  · exact cells47
  · exact cells48
  · exact cells49
  · exact cells50
  · exact cells51
  · exact cells52
  · exact cells53
  · exact cells54
  · exact cells55
  · exact cells56
  · exact cells57
  · exact cells58
  · exact cells59
  · exact cells60
  · exact cells61
  · exact cells62
  · exact cells63
end T20.Dihedral.N64
