import T20.Chamber.Kernel
namespace T20.Chamber
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem steps0_0 : (List.range' 0 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_12 : (List.range' 12 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_24 : (List.range' 24 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_36 : (List.range' 36 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_48 : (List.range' 48 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_60 : (List.range' 60 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_72 : (List.range' 72 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_84 : (List.range' 84 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_96 : (List.range' 96 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_108 : (List.range' 108 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_120 : (List.range' 120 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_132 : (List.range' 132 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_144 : (List.range' 144 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_156 : (List.range' 156 12).all (rowOK 0) = true := by decide +kernel
private theorem steps0_168 : (List.range' 168 6).all (rowOK 0) = true := by decide +kernel
theorem flow0 (n : Nat) (hn : n < 174) : rowOK 0 n = true := by
  by_cases h0 : n < 12
  · exact List.all_eq_true.mp steps0_0 _ (by simp only [List.mem_range'_1];omega)
  by_cases h12 : n < 24
  · exact List.all_eq_true.mp steps0_12 _ (by simp only [List.mem_range'_1];omega)
  by_cases h24 : n < 36
  · exact List.all_eq_true.mp steps0_24 _ (by simp only [List.mem_range'_1];omega)
  by_cases h36 : n < 48
  · exact List.all_eq_true.mp steps0_36 _ (by simp only [List.mem_range'_1];omega)
  by_cases h48 : n < 60
  · exact List.all_eq_true.mp steps0_48 _ (by simp only [List.mem_range'_1];omega)
  by_cases h60 : n < 72
  · exact List.all_eq_true.mp steps0_60 _ (by simp only [List.mem_range'_1];omega)
  by_cases h72 : n < 84
  · exact List.all_eq_true.mp steps0_72 _ (by simp only [List.mem_range'_1];omega)
  by_cases h84 : n < 96
  · exact List.all_eq_true.mp steps0_84 _ (by simp only [List.mem_range'_1];omega)
  by_cases h96 : n < 108
  · exact List.all_eq_true.mp steps0_96 _ (by simp only [List.mem_range'_1];omega)
  by_cases h108 : n < 120
  · exact List.all_eq_true.mp steps0_108 _ (by simp only [List.mem_range'_1];omega)
  by_cases h120 : n < 132
  · exact List.all_eq_true.mp steps0_120 _ (by simp only [List.mem_range'_1];omega)
  by_cases h132 : n < 144
  · exact List.all_eq_true.mp steps0_132 _ (by simp only [List.mem_range'_1];omega)
  by_cases h144 : n < 156
  · exact List.all_eq_true.mp steps0_144 _ (by simp only [List.mem_range'_1];omega)
  by_cases h156 : n < 168
  · exact List.all_eq_true.mp steps0_156 _ (by simp only [List.mem_range'_1];omega)
  by_cases h168 : n < 174
  · exact List.all_eq_true.mp steps0_168 _ (by simp only [List.mem_range'_1];omega)
  omega
#print axioms flow0
end T20.Chamber
