import T20.Chamber.Kernel
namespace T20.Chamber
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem steps1_0 : (List.range' 0 12).all (rowOK 1) = true := by decide +kernel
private theorem steps1_12 : (List.range' 12 12).all (rowOK 1) = true := by decide +kernel
private theorem steps1_24 : (List.range' 24 12).all (rowOK 1) = true := by decide +kernel
private theorem steps1_36 : (List.range' 36 12).all (rowOK 1) = true := by decide +kernel
private theorem steps1_48 : (List.range' 48 12).all (rowOK 1) = true := by decide +kernel
private theorem steps1_60 : (List.range' 60 12).all (rowOK 1) = true := by decide +kernel
private theorem steps1_72 : (List.range' 72 12).all (rowOK 1) = true := by decide +kernel
private theorem steps1_84 : (List.range' 84 5).all (rowOK 1) = true := by decide +kernel
theorem flow1 (n : Nat) (hn : n < 89) : rowOK 1 n = true := by
  by_cases h0 : n < 12
  · exact List.all_eq_true.mp steps1_0 _ (by simp only [List.mem_range'_1];omega)
  by_cases h12 : n < 24
  · exact List.all_eq_true.mp steps1_12 _ (by simp only [List.mem_range'_1];omega)
  by_cases h24 : n < 36
  · exact List.all_eq_true.mp steps1_24 _ (by simp only [List.mem_range'_1];omega)
  by_cases h36 : n < 48
  · exact List.all_eq_true.mp steps1_36 _ (by simp only [List.mem_range'_1];omega)
  by_cases h48 : n < 60
  · exact List.all_eq_true.mp steps1_48 _ (by simp only [List.mem_range'_1];omega)
  by_cases h60 : n < 72
  · exact List.all_eq_true.mp steps1_60 _ (by simp only [List.mem_range'_1];omega)
  by_cases h72 : n < 84
  · exact List.all_eq_true.mp steps1_72 _ (by simp only [List.mem_range'_1];omega)
  by_cases h84 : n < 89
  · exact List.all_eq_true.mp steps1_84 _ (by simp only [List.mem_range'_1];omega)
  omega
#print axioms flow1
end T20.Chamber
