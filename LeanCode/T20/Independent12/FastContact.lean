import T20.Independent12.FastContactPart0009
namespace T20.Bern.FaceH425PT0.Fresh
open CAP.Bernstein T20.Bern
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified : Sign box slack negDet := sign_of_ordered_tree allSorted
#print axioms certified
end T20.Bern.FaceH425PT0.Fresh
