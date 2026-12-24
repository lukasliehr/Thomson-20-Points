import T20.OctaPhysicalPairs
namespace T20.Octa.Canonical
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem pairRoots0 : Accounting.DiagonalsOK 0 1 ∧ Accounting.DiagonalsOK 1 0 := by decide +kernel
theorem pairRoots175 : Accounting.DiagonalsOK 14 15 ∧ Accounting.DiagonalsOK 15 14 := by decide +kernel
end T20.Octa.Canonical
