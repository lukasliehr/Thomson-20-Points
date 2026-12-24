import T20.OctaPairReceipt00
import T20.OctaPairReceipt01
import T20.OctaPairReceipt02
import T20.OctaPairReceipt03
import T20.OctaPairReceipt04
import T20.OctaPairReceipt05
import T20.OctaPairReceipt06
import T20.OctaPairReceipt07
import T20.OctaPairReceipt08
import T20.OctaPairReceipt09
import T20.OctaPairReceipt10
import T20.OctaPairReceipt11
import T20.OctaPairReceipt12
import T20.OctaPairReceipt13
import T20.OctaPairReceipt14
import T20.OctaPairReceipt15
import T20.OctaPairReceipt16
import T20.OctaPairReceipt17
import T20.OctaPairReceipt18
import T20.OctaPairReceipt19
import T20.OctaPairReceipt20
import T20.OctaPairReceipt21
import T20.OctaPairReceipt22
import T20.OctaPairReceipt23
import T20.OctaPairReceipt24
import T20.OctaPairReceipt25
import T20.OctaPairReceipt26
import T20.OctaPairReceipt27
import T20.OctaPairReceipt28
import T20.OctaPairReceipt29
import T20.OctaPairReceipt30
import T20.OctaPairReceipt31
import T20.OctaPairReceipt32
import T20.OctaPairReceipt33
import T20.OctaPairReceipt34
import T20.OctaPairReceipt35
import T20.OctaPairReceipt36
import T20.OctaPairReceipt37
import T20.OctaPairReceipt38
import T20.OctaPairReceipt39
import T20.OctaPairReceipt40
import T20.OctaPairReceipt41
import T20.OctaPairReceipt42
import T20.OctaPairReceipt43
import T20.OctaPairReceipt44
import T20.OctaPairReceipt45
import T20.OctaPairReceipt46
import T20.OctaPairReceipt47
namespace T20.Octa.PairExpansion
set_option maxHeartbeats 0
set_option maxRecDepth 12000
theorem receipts (i j : Fin 20) (ij : i<j) : agree (data i j).K (rhs i j) = true ∧ ZonalMatch i j := by
  fin_cases i <;> fin_cases j <;> norm_num at ij
  · exact pairCheck_0_1
  · exact pairCheck_0_2
  · exact pairCheck_0_3
  · exact pairCheck_0_4
  · exact pairCheck_0_5
  · exact pairCheck_0_6
  · exact pairCheck_0_7
  · exact pairCheck_0_8
  · exact pairCheck_0_9
  · exact pairCheck_0_10
  · exact pairCheck_0_11
  · exact pairCheck_0_12
  · exact pairCheck_0_13
  · exact pairCheck_0_14
  · exact pairCheck_0_15
  · exact pairCheck_0_16
  · exact pairCheck_0_17
  · exact pairCheck_0_18
  · exact pairCheck_0_19
  · exact pairCheck_1_2
  · exact pairCheck_1_3
  · exact pairCheck_1_4
  · exact pairCheck_1_5
  · exact pairCheck_1_6
  · exact pairCheck_1_7
  · exact pairCheck_1_8
  · exact pairCheck_1_9
  · exact pairCheck_1_10
  · exact pairCheck_1_11
  · exact pairCheck_1_12
  · exact pairCheck_1_13
  · exact pairCheck_1_14
  · exact pairCheck_1_15
  · exact pairCheck_1_16
  · exact pairCheck_1_17
  · exact pairCheck_1_18
  · exact pairCheck_1_19
  · exact pairCheck_2_3
  · exact pairCheck_2_4
  · exact pairCheck_2_5
  · exact pairCheck_2_6
  · exact pairCheck_2_7
  · exact pairCheck_2_8
  · exact pairCheck_2_9
  · exact pairCheck_2_10
  · exact pairCheck_2_11
  · exact pairCheck_2_12
  · exact pairCheck_2_13
  · exact pairCheck_2_14
  · exact pairCheck_2_15
  · exact pairCheck_2_16
  · exact pairCheck_2_17
  · exact pairCheck_2_18
  · exact pairCheck_2_19
  · exact pairCheck_3_4
  · exact pairCheck_3_5
  · exact pairCheck_3_6
  · exact pairCheck_3_7
  · exact pairCheck_3_8
  · exact pairCheck_3_9
  · exact pairCheck_3_10
  · exact pairCheck_3_11
  · exact pairCheck_3_12
  · exact pairCheck_3_13
  · exact pairCheck_3_14
  · exact pairCheck_3_15
  · exact pairCheck_3_16
  · exact pairCheck_3_17
  · exact pairCheck_3_18
  · exact pairCheck_3_19
  · exact pairCheck_4_5
  · exact pairCheck_4_6
  · exact pairCheck_4_7
  · exact pairCheck_4_8
  · exact pairCheck_4_9
  · exact pairCheck_4_10
  · exact pairCheck_4_11
  · exact pairCheck_4_12
  · exact pairCheck_4_13
  · exact pairCheck_4_14
  · exact pairCheck_4_15
  · exact pairCheck_4_16
  · exact pairCheck_4_17
  · exact pairCheck_4_18
  · exact pairCheck_4_19
  · exact pairCheck_5_6
  · exact pairCheck_5_7
  · exact pairCheck_5_8
  · exact pairCheck_5_9
  · exact pairCheck_5_10
  · exact pairCheck_5_11
  · exact pairCheck_5_12
  · exact pairCheck_5_13
  · exact pairCheck_5_14
  · exact pairCheck_5_15
  · exact pairCheck_5_16
  · exact pairCheck_5_17
  · exact pairCheck_5_18
  · exact pairCheck_5_19
  · exact pairCheck_6_7
  · exact pairCheck_6_8
  · exact pairCheck_6_9
  · exact pairCheck_6_10
  · exact pairCheck_6_11
  · exact pairCheck_6_12
  · exact pairCheck_6_13
  · exact pairCheck_6_14
  · exact pairCheck_6_15
  · exact pairCheck_6_16
  · exact pairCheck_6_17
  · exact pairCheck_6_18
  · exact pairCheck_6_19
  · exact pairCheck_7_8
  · exact pairCheck_7_9
  · exact pairCheck_7_10
  · exact pairCheck_7_11
  · exact pairCheck_7_12
  · exact pairCheck_7_13
  · exact pairCheck_7_14
  · exact pairCheck_7_15
  · exact pairCheck_7_16
  · exact pairCheck_7_17
  · exact pairCheck_7_18
  · exact pairCheck_7_19
  · exact pairCheck_8_9
  · exact pairCheck_8_10
  · exact pairCheck_8_11
  · exact pairCheck_8_12
  · exact pairCheck_8_13
  · exact pairCheck_8_14
  · exact pairCheck_8_15
  · exact pairCheck_8_16
  · exact pairCheck_8_17
  · exact pairCheck_8_18
  · exact pairCheck_8_19
  · exact pairCheck_9_10
  · exact pairCheck_9_11
  · exact pairCheck_9_12
  · exact pairCheck_9_13
  · exact pairCheck_9_14
  · exact pairCheck_9_15
  · exact pairCheck_9_16
  · exact pairCheck_9_17
  · exact pairCheck_9_18
  · exact pairCheck_9_19
  · exact pairCheck_10_11
  · exact pairCheck_10_12
  · exact pairCheck_10_13
  · exact pairCheck_10_14
  · exact pairCheck_10_15
  · exact pairCheck_10_16
  · exact pairCheck_10_17
  · exact pairCheck_10_18
  · exact pairCheck_10_19
  · exact pairCheck_11_12
  · exact pairCheck_11_13
  · exact pairCheck_11_14
  · exact pairCheck_11_15
  · exact pairCheck_11_16
  · exact pairCheck_11_17
  · exact pairCheck_11_18
  · exact pairCheck_11_19
  · exact pairCheck_12_13
  · exact pairCheck_12_14
  · exact pairCheck_12_15
  · exact pairCheck_12_16
  · exact pairCheck_12_17
  · exact pairCheck_12_18
  · exact pairCheck_12_19
  · exact pairCheck_13_14
  · exact pairCheck_13_15
  · exact pairCheck_13_16
  · exact pairCheck_13_17
  · exact pairCheck_13_18
  · exact pairCheck_13_19
  · exact pairCheck_14_15
  · exact pairCheck_14_16
  · exact pairCheck_14_17
  · exact pairCheck_14_18
  · exact pairCheck_14_19
  · exact pairCheck_15_16
  · exact pairCheck_15_17
  · exact pairCheck_15_18
  · exact pairCheck_15_19
  · exact pairCheck_16_17
  · exact pairCheck_16_18
  · exact pairCheck_16_19
  · exact pairCheck_17_18
  · exact pairCheck_17_19
  · exact pairCheck_18_19
theorem all_pair_accounts (i j : Fin 20) (ij : i<j) (x : ℝ) :
    Marked.ev x (data i j).K = Marked.ev x (rhs i j) := agree_sound (receipts i j ij).1 x
#print axioms all_pair_accounts
end T20.Octa.PairExpansion
