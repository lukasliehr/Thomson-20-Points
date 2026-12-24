import T20.AngleGrid8_0
import T20.AngleGrid8_1
import T20.AngleGrid8_2
import T20.AngleGrid8_3
import T20.AngleGrid8_4
import T20.AngleGrid8_5
import T20.AngleGrid8_6
import T20.AngleGrid8_7
import T20.AngleGrid8_8
namespace T20.C17Angles8
theorem slices (i : Fin 9) : (List.range 9).all (fun j => (List.range 9).all (nodeOK i.val j)) = true := by
  fin_cases i
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5
  · exact slice6
  · exact slice7
  · exact slice8
theorem accepted (i j k : Fin 9) : nodeOK i.val j.val k.val = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (slices i) j.val (List.mem_range.mpr j.isLt)) k.val (List.mem_range.mpr k.isLt)

theorem allAngles (i j k : Fin 9) : AngleBound (dataWord i j k 0) (Real.arccos (sphereCos i j k)) ∧
    AngleBound (dataWord i j k 1) (Real.arccos (sphereCos j k i)) ∧ AngleBound (dataWord i j k 2) (Real.arccos (sphereCos k i j)) := by
  have h := accepted i j k
  simp only [nodeOK,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] at h
  rw [h.2.2.2.1,h.2.2.2.2]
  exact ⟨vertex i j k (accepted i j k),vertex j k i (accepted j k i),vertex k i j (accepted k i j)⟩
#print axioms allAngles
end T20.C17Angles8
