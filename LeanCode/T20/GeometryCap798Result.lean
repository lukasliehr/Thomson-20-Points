import T20.GeometryCap798Bound
import T20.GeometryCap798Bind2
import T20.GeometryCap798Bind3
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Dummy
theorem actual798 : cap798.Valid := cap798Valid physical798_2 physical798_3
theorem support798 {Y : Config} (hy : minimizes Y) (n : V) (hn : ‖n‖=1) :
    ∃ i, (798/1000:ℝ)<⟪n,Y i⟫ :=
  support798_of_valid actual798 hy.1 (stationary_of_minimizes hy) (Separation.minimizer_ceiling hy).le n hn
theorem hull798 {Y : Config} (hy : minimizes Y) :
    Metric.closedBall (0:V) (798/1000) ⊆ interior (convexHull ℝ (Set.range Y)) :=
  closedBall_interior_hull hy.1 (support798 hy)
def facets798 {Y : Config} (hy : minimizes Y) : CaseGeometry.Faceted Y :=
  CaseGeometry.chooseFacets hy.1 (by norm_num : (0:ℝ)≤798/1000) (support798 hy)
#print axioms support798
#print axioms hull798
end T20.Dummy
