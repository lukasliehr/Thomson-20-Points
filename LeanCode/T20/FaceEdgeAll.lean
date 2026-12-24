import T20.FaceEdgeRows00
import T20.FaceEdgeRows01
import T20.FaceEdgeRows02
import T20.FaceEdgeRows03
import T20.FaceEdgeRows04
import T20.FaceEdgeRows05
import T20.FaceEdgeRows06
import T20.FaceEdgeRows07
import T20.FaceEdgeRows08
import T20.FaceEdgeRows09
import T20.FaceEdgeRows10
import T20.FaceEdgeRows11
namespace T20.FaceEdge
private theorem group_rows (q : Fin 12) (r : Fin 10) : CellFloors ⟨10*q.val+r.val,by omega⟩ := by
  fin_cases q
  · exact rows00 r
  · exact rows01 r
  · exact rows02 r
  · exact rows03 r
  · exact rows04 r
  · exact rows05 r
  · exact rows06 r
  · exact rows07 r
  · exact rows08 r
  · exact rows09 r
  · exact rows10 r
  · exact rows11 r
theorem all_floors (x : Fin 120) : CellFloors x := by
  let q : Fin 12 := ⟨x.val/10,by omega⟩
  let r : Fin 10 := ⟨x.val%10,Nat.mod_lt _ (by decide)⟩
  have eq : x = ⟨10*q.val+r.val,by omega⟩ := Fin.ext (Nat.div_add_mod _ _).symm
  exact eq ▸ group_rows q r
#print axioms all_floors
end T20.FaceEdge
