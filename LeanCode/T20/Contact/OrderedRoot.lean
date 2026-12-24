import T20.GeometryFaceH425PT0Data
import T20.Contact.SortedSign

namespace T20.Bern.FaceH425PT0
open CAP.Bernstein Sorted
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem sign_of_sorted (tree : SafeOn small origin lo aux) :
    Counts.Code.OrderedSign box slack negDet := by
  intro x y z hx hy hz xy yz det
  let w : ℕ → ℝ := fun a => if a=0 then x else if a=1 then y else z
  let u : ℕ → ℝ := fun a => 1-w a
  have hv : ∀ a,0≤w a := by intro a; dsimp [w];split_ifs <;> first | exact hx.1 | exact hy.1 | exact hz.1
  have hu : ∀ a,0≤u a := by intro a; dsimp [u,w];split_ifs <;> linarith only [hx.2,hy.2,hz.2]
  have g : Guard origin u w := by
    refine ⟨w,?_,?_,fun i=>?_⟩
    · exact xy
    · exact yz
    · simp [u,origin,Bin.At,base]
  have e1 : box.q1*x=box.c1+box.w1*x-box.o1 := by simp [box]
  have e2 : box.q2*y=box.c2+box.w2*y-box.o2 := by simp [box]
  have e3 : box.q3*z=box.c3+box.w3*z-box.o3 := by simp [box]
  by_contra! bad
  have X := root_bad box slack rootX_ok x y z x y z e1 e2 e3 true bad.le (fun _ => bad)
  have Y := root_bad box negDet rootY_ok x y z x y z e1 e2 e3 false det (by simp)
  exact tree u w hu hv g (bad_slim pre cap dominance₁ hu hv X) (bad_slim pre cap dominance₂ hu hv Y)
#print axioms sign_of_sorted
end T20.Bern.FaceH425PT0
