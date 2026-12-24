import Mathlib.Tactic
import T20.StrongCross0
import T20.StrongCross1
import T20.StrongCross2
import T20.StrongCross3
import T20.StrongCross4
import T20.StrongCross5
import T20.StrongCross6
namespace T20.GeometryStrongCrossing
theorem allBins (j : Fin 7) (i : Fin 2500) : Cell j i := by
  let b : Fin 50 := ⟨i.val/50, by have := i.isLt; omega⟩
  let k : Fin 50 := ⟨i.val%50, Nat.mod_lt _ (by decide)⟩
  have h : cellIndex b k = i := Fin.ext (Nat.div_add_mod i.val 50)
  rw [← h]
  fin_cases j
  · exact row0 b k
  · exact row1 b k
  · exact row2 b k
  · exact row3 b k
  · exact row4 b k
  · exact row5 b k
  · exact row6 b k
theorem bounds (j : Fin 7) (i : Fin 2500) (hc : 0 ≤ c j i)
    (hm : p j+(1-p j)*lo i ≤ B+(b-B)*c j i)
    (hr : r j i ≤ P+(1-P)*(c j i)^2) : Conclusions j i := by
  rcases (allBins j i).2 with hf | hf | hf | h
  · exact (not_lt_of_ge hc hf).elim
  · exact (not_lt_of_ge hm hf).elim
  · exact (not_lt_of_ge hr hf).elim
  · exact h
#print axioms bounds
end T20.GeometryStrongCrossing
