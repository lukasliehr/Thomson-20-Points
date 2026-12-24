import T20.FaceLeaf0Bounds
import T20.FaceLeaf0Bindings
import T20.FaceLeaf0Projections
import T20.FaceLeaf0Sum
import T20.FaceLeaf0Geometry
import T20.FaceLeaf0Angles

namespace T20.FaceLeaf0
/-- At every choice of adaptive cubes and admissible barycentric weights in the first
stored signed leaf, all table contributions together exceed the global ceiling. -/
theorem table_exclusion (u : LeafPoint) : (150881568334:ℝ)/10^9 < tableValue u :=
  sum_lower binds_all projects_all covers_all u
#print axioms table_exclusion
#print axioms certLines_all
end T20.FaceLeaf0
