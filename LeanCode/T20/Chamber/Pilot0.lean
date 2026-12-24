import T20.Chamber.PairCode
import T20.Chamber.Factors0
namespace T20.Chamber.Price.Source0
open T20.Chamber.Price.Circuit
set_option maxHeartbeats 0
set_option maxRecDepth 190000
set_option Elab.async false

theorem checkedPair0 : pairCheck data book0 0 = true := by decide +kernel
#print axioms checkedPair0
end T20.Chamber.Price.Source0
