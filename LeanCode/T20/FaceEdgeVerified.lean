import T20.FaceEdgePhysical
import T20.FaceEdgeAll
namespace T20.FaceEdge
open Finset
noncomputable section
theorem table_bound (x : Fin 120) (u t r : ℝ) (hu : 0≤u) (hv : u≤1)
    (atCell : t=(left x:ℝ)+((right x:ℝ)-(left x:ℝ))*u) (hr : 0<r) (ch : r^2=2-2*t)
    (g : Fin 11 → ℤ) (g0 : 0≤g 0) :
    ∑ j, weight u j * (∑ l, (g l:ℝ)*(stored x j l:ℝ) + ∑ l, ((min 0 (g l):ℤ):ℝ)) ≤
      ∑ l,(g l:ℝ)*(2^26*feature l t r) :=
  signed_cell x (all_floors x) u t r hu hv atCell hr ch g g0
#print axioms table_bound
end
end T20.FaceEdge
