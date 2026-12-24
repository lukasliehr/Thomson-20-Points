import T20.Chamber.TripleTable1
import T20.Chamber.Pair1B00
import T20.Chamber.Pair1B01
import T20.Chamber.Pair1B02
import T20.Chamber.Pair1B03
import T20.Chamber.Pair1B04
import T20.Chamber.Pair1B05
import T20.Chamber.Pair1B06
import T20.Chamber.Pair1B07
import T20.Chamber.Pair1B08
import T20.Chamber.Pair1B09
import T20.Chamber.Pair1B10

namespace T20.Chamber.Price
open Finset
noncomputable section
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false

def bank1 : Array Single := #[p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7, p1_8, p1_9, p1_10, p1_11, p1_12, p1_13, p1_14, p1_15, p1_16, p1_17, p1_18, p1_19, p1_20, p1_7, p1_21, p1_22, p1_23, p1_3, p1_24, p1_25, p1_26, p1_27, p1_28, p1_29, p1_30, p1_31, p1_32, p1_33, p1_34, p1_35, p1_36, p1_37, p1_38, p1_39, p1_40, p1_41, p1_42, p1_43, p1_44, p1_45, p1_46, p1_47, p1_48, p1_49, p1_50, p1_27, p1_51, p1_52, p1_53, p1_54, p1_55, p1_56, p1_57, p1_58, p1_49, p1_59, p1_60, p1_61, p1_62, p1_59, p1_63, p1_28, p1_64, p1_65, p1_55, p1_66, p1_67, p1_68, p1_69, p1_42, p1_57, p1_70, p1_71, p1_72, p1_60, p1_73, p1_74, p1_75, p1_56, p1_67, p1_76, p1_71, p1_59, p1_43, p1_58, p1_77, p1_59, p1_78, p1_61, p1_79, p1_30, p1_80, p1_81, p1_82, p1_72, p1_78, p1_83, p1_84, p1_85, p1_86, p1_44, p1_62, p1_87, p1_31, p1_51, p1_52, p1_60, p1_61, p1_45, p1_59, p1_88, p1_58, p1_84, p1_59, p1_89, p1_32, p1_64, p1_90, p1_71, p1_46, p1_60, p1_68, p1_77, p1_85, p1_88, p1_91, p1_92, p1_69, p1_59, p1_47, p1_61, p1_71, p1_59, p1_86, p1_58, p1_93, p1_26, p1_64, p1_94, p1_55, p1_66, p1_67, p1_95, p1_51, p1_96, p1_7, p1_41, p1_56, p1_67, p1_76, p1_82, p1_52, p1_97, p1_21, p1_35, p1_98, p1_37, p1_38, p1_39, p1_99, p1_1, p1_51, p1_52, p1_53, p1_54, p1_100, p1_23, p1_64, p1_101, p1_55, p1_102, p1_3, p1_75, p1_56, p1_103, p1_24, p1_80, p1_104, p1_5, p1_105, p1_20, p1_106]
def book1 : Certificate where
  single p := bank1[p.val]?.getD p1_0
  line := line1
  trace := 245711213949695739738

theorem trace1 : (1216702999398979287483841:ℚ)/4951760157141521099596496896 ≤ (book1.trace:ℚ)/10^24 := by decide +kernel
theorem range1 : book1.rangeOK 1 := by unfold Certificate.rangeOK; decide +kernel
theorem fee_total1 : book1.loss = (62908494229576767:ℤ) := by decide +kernel
theorem income1 : book1.total = (150881920785746660595138889:ℤ) := triple_total1
theorem paid1 : bill 1 ≤ book1.total - book1.trace - book1.loss := by
  rw [income1,fee_total1]
  decide +kernel

theorem final1 (balanced : book1.Balance 1) : LastComparison 1 :=
  Certificate.last range1 paid1 balanced
#print axioms final1

end
end T20.Chamber.Price
