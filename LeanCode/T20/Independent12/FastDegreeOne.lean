import T20.Independent12.FastDegreeOnePart0008
namespace T20.Bern.HullDegreeT1.Fresh
open CAP.Bernstein T20.Bern
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified : V16.Sign box slack negDet := sign_of_ordered_tree allSorted
#print axioms certified
end T20.Bern.HullDegreeT1.Fresh
