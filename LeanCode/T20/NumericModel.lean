import T20.NumericChord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace T20.Numeric
private theorem addV (x y : Value) : (x.add y).real=x.real+y.real := rfl
private theorem subV (x y : Value) : (x.sub y).real=x.real-y.real := rfl
private theorem mulV (x y : Value) : (x.mul y).real=x.real*y.real := rfl
private theorem sqrtV (x : Value) : x.sqrt.real=Real.sqrt x.real := rfl
private theorem natV (a : ℕ) : (Value.nat a).real=(a:ℝ) := rfl
private theorem ratV (a d : ℕ) : (Value.rat a d).real=(a:ℝ)/d := rfl
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem numericRows_eq_conf (p : Fin 3 → Value) (i : Fin 20) :
    vec (rows p i.val) = T20.conf (fun k => (p k).real) i := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  fin_cases i <;> ext c <;> fin_cases c <;>
    norm_num [h20,h21,h10,vec,rows,rot,T20.conf,T20.turn,addV,subV,mulV,sqrtV,natV,ratV,sq,Matrix.cons_val] <;> ring <;> simp

theorem energy_eq_model (p : Fin 3 → Value)
    (hn : ∀ i, ‖T20.conf (fun k => (p k).real) i‖ = 1) :
    (totalEnergy p).real = T20.energy (T20.conf (fun k => (p k).real)) := by
  simpa only [numericRows_eq_conf,T20.energy] using
    (totalChord p (fun i => by simpa only [numericRows_eq_conf] using hn i))
#print axioms energy_eq_model
end T20.Numeric
