import T20.Independent12.FastContactTwoPart0008
namespace T20.Bern.FaceH425PT2.Fresh
open CAP.Bernstein T20.Bern
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem certified : Sign box slack negDet := by
  intro x y z hx hy hz h
  exact parts_sound box slack negDet rootX_ok rootY_ok
    (expand_safe pre cap dominance₁ dominance₂ allSorted) x y z
    (by simpa [box] using hx.1) (by simpa [box] using hx.2)
    (by simpa [box] using hy.1) (by simpa [box] using hy.2)
    (by simpa [box] using hz.1) (by simpa [box] using hz.2) h
#print axioms certified
end T20.Bern.FaceH425PT2.Fresh
