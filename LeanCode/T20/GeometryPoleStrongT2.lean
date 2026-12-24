import T20.GeometryPoleStrongT2Part016
namespace T20.Bern.PoleStrongT2
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false


theorem certified (x y z : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (h : pEval box negDet x y z ≤ 0) : 0 ≤ pEval box slack x y z :=
  T20.Bern.parts_sound box slack negDet rootX_ok rootY_ok
    (expand_safe pre cap dominance₁ dominance₂ node) x y z
    (by simpa [box] using hx.1) (by simpa [box] using hx.2)
    (by simpa [box] using hy.1) (by simpa [box] using hy.2)
    (by simpa [box] using hz.1) (by simpa [box] using hz.2) h

#print axioms certified

end T20.Bern.PoleStrongT2
