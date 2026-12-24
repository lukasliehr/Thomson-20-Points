import T20.GridCosine8_0
import T20.GridCosine8_1
import T20.GridCosine8_2
import T20.GridCosine8_3
import T20.GridCosine8_4
import T20.GridCosine8_5
import T20.GridCosine8_6
import T20.GridCosine8_7
import T20.GridCosine8_8
namespace T20.Support8
theorem allCosCuts (i j k : Node) (axis : Fin 3) (e : Fin 4) : cosCut i j k axis e := by
  fin_cases i
  · exact cosineSlab0 j k axis e
  · exact cosineSlab1 j k axis e
  · exact cosineSlab2 j k axis e
  · exact cosineSlab3 j k axis e
  · exact cosineSlab4 j k axis e
  · exact cosineSlab5 j k axis e
  · exact cosineSlab6 j k axis e
  · exact cosineSlab7 j k axis e
  · exact cosineSlab8 j k axis e
noncomputable section
theorem allCosines (i j k : Node) (axis : Fin 3) (e : Fin 4) :
    let (u,v,w) := coords i j k axis
    (edgeWeight (u:ℝ))^(2*e.val+1)*chordCos (u:ℝ) (v:ℝ) (w:ℝ) ≤ (rCos i j k (axis.val*4+e.val):ℝ)/S :=
  cosCut_sound (allCosCuts i j k axis e)
#print axioms allCosines
end
end T20.Support8
