import T20.Chamber.TripleTable0
import T20.Chamber.Pair0B00
import T20.Chamber.Pair0B01
import T20.Chamber.Pair0B02
import T20.Chamber.Pair0B03
import T20.Chamber.Pair0B04
import T20.Chamber.Pair0B05
import T20.Chamber.Pair0B06
import T20.Chamber.Pair0B07
import T20.Chamber.Pair0B08
import T20.Chamber.Pair0B09
import T20.Chamber.Pair0B10
import T20.Chamber.Pair0B11
import T20.Chamber.Pair0B12
import T20.Chamber.Pair0B13
import T20.Chamber.Pair0B14
import T20.Chamber.Pair0B15
import T20.Chamber.Pair0B16
import T20.Chamber.Pair0B17

namespace T20.Chamber.Price
open Finset
noncomputable section
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false

def bank0 : Array Single := #[p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7, p0_8, p0_9, p0_10, p0_11, p0_12, p0_13, p0_14, p0_15, p0_16, p0_17, p0_18, p0_19, p0_20, p0_21, p0_22, p0_23, p0_24, p0_25, p0_26, p0_27, p0_28, p0_29, p0_30, p0_31, p0_32, p0_33, p0_34, p0_35, p0_36, p0_1, p0_37, p0_38, p0_39, p0_40, p0_41, p0_42, p0_43, p0_44, p0_45, p0_46, p0_47, p0_48, p0_49, p0_50, p0_51, p0_52, p0_3, p0_53, p0_54, p0_55, p0_7, p0_56, p0_57, p0_58, p0_11, p0_59, p0_60, p0_14, p0_61, p0_62, p0_12, p0_63, p0_64, p0_65, p0_66, p0_67, p0_68, p0_69, p0_70, p0_71, p0_72, p0_73, p0_74, p0_75, p0_76, p0_72, p0_77, p0_78, p0_79, p0_80, p0_81, p0_82, p0_83, p0_84, p0_85, p0_86, p0_87, p0_88, p0_89, p0_90, p0_91, p0_92, p0_93, p0_94, p0_95, p0_96, p0_97, p0_98, p0_99, p0_100, p0_101, p0_102, p0_103, p0_104, p0_105, p0_106, p0_107, p0_108, p0_109, p0_110, p0_111, p0_112, p0_113, p0_114, p0_115, p0_116, p0_117, p0_118, p0_119, p0_120, p0_121, p0_122, p0_123, p0_124, p0_125, p0_121, p0_126, p0_127, p0_128, p0_129, p0_130, p0_131, p0_132, p0_133, p0_134, p0_135, p0_136, p0_137, p0_138, p0_139, p0_140, p0_141, p0_142, p0_143, p0_144, p0_145, p0_146, p0_147, p0_148, p0_149, p0_79, p0_150, p0_151, p0_152, p0_153, p0_154, p0_155, p0_156, p0_157, p0_153, p0_158, p0_159, p0_160, p0_161, p0_162, p0_163, p0_164, p0_165, p0_166, p0_167, p0_168, p0_169, p0_170, p0_171, p0_160, p0_172, p0_173, p0_174, p0_175, p0_176, p0_177, p0_164]
def book0 : Certificate where
  single p := bank0[p.val]?.getD p0_0
  line := line0
  trace := 1016209254244058840084

theorem trace0 : (1258006124121057192341853:ℚ)/1237940039285380274899124224 ≤ (book0.trace:ℚ)/10^24 := by decide +kernel
theorem range0 : book0.rangeOK 0 := by unfold Certificate.rangeOK; decide +kernel
theorem fee_total0 : book0.loss = (27380197408947203:ℤ) := by decide +kernel
theorem income0 : book0.total = (150882618795323198558922030:ℤ) := triple_total0
theorem paid0 : bill 0 ≤ book0.total - book0.trace - book0.loss := by
  rw [income0,fee_total0]
  decide +kernel

theorem final0 (balanced : book0.Balance 0) : LastComparison 0 :=
  Certificate.last range0 paid0 balanced
#print axioms final0

end
end T20.Chamber.Price
