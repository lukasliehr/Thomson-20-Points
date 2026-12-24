import T20.FaceNonedgeCol0
import T20.FaceNonedgeCol1
import T20.FaceNonedgeCol2
import T20.FaceNonedgeCol3
import T20.FaceNonedgeCol4
import T20.FaceNonedgeCol5
import T20.FaceNonedgeCol6
import T20.FaceNonedgeCol7
import T20.FaceNonedgeCol8
import T20.FaceNonedgeCol9
import T20.FaceNonedgeCol10
import T20.FaceNonedgeCol11
namespace T20.FaceNonedge
theorem all_bind (s : Fin 12) : binding s := by
  fin_cases s <;> first | exact binds0 | exact binds1 | exact binds2 | exact binds3 | exact binds4 | exact binds5 | exact binds6 | exact binds7 | exact binds8 | exact binds9 | exact binds10 | exact binds11
#print axioms all_bind
end T20.FaceNonedge
