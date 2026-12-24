import T20.OctaPhysical
namespace T20.Octa
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def biasNumerator : Array Int := #[1461697530271, 1360654487324, 1461697530271, 1360654487324, 1360654487324, 1461697530271, 1360654487324, 1222026993592, 1360654487324, 1461697530271, 1360654487324, 1222026993592, 1360654487324, 1461697530271, 1360654487324, 1360654487324, 1360654487324, 1461697530271, 1360654487324, 1360654487324]
def biasQ (i : Fin 20) : ℚ := (biasNumerator[i.val]!:ℚ)/2^56
theorem bias_checked : ∀ i : Fin 20, biasNumerator[i.val]! =
    ∑ c ∈ Finset.range FactorData.rootCols[rootBlock i 0]!,
      (sdig 32 ((FactorData.roots[rootBlock i 0]!)[0]!) c)^2 := by decide +kernel
theorem bias_total : (∑ i : Fin 20, biasQ i) = 13771046508349/36028797018963968 := by decide +kernel
theorem bias_matches_root_trace : (∑ i : Fin 20, biasQ i) = tr roots := bias_total.trans trace_charges.1.symm
end
end T20.Octa
