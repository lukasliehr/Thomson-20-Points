import T20.ActionA000
import T20.ActionA001
import T20.ActionA010
import T20.ActionA011
import T20.ActionA100
import T20.ActionA101
import T20.ActionA110
import T20.ActionA111
import T20.ActionA200
import T20.ActionA201
import T20.ActionA210
import T20.ActionA211
namespace T20.Action
def perm (k : SymKey) : Fin 20 → Fin 20 :=
  match k with
  | (0,false,false) => permA000
  | (0,false,true) => permA001
  | (0,true,false) => permA010
  | (0,true,true) => permA011
  | (1,false,false) => permA100
  | (1,false,true) => permA101
  | (1,true,false) => permA110
  | (1,true,true) => permA111
  | (2,false,false) => permA200
  | (2,false,true) => permA201
  | (2,true,false) => permA210
  | (2,true,true) => permA211
theorem perm_onto : ∀ k, Function.Surjective (perm k) := by decide +kernel
theorem rows (p : Fin 3 → ℝ) (k : SymKey) (i : Fin 20) : symMap k (conf p i) = conf p (perm k i) := by
  rcases k with ⟨j,v,h⟩
  fin_cases j <;> cases v <;> cases h
  · exact rowsA000 p i
  · exact rowsA001 p i
  · exact rowsA010 p i
  · exact rowsA011 p i
  · exact rowsA100 p i
  · exact rowsA101 p i
  · exact rowsA110 p i
  · exact rowsA111 p i
  · exact rowsA200 p i
  · exact rowsA201 p i
  · exact rowsA210 p i
  · exact rowsA211 p i
theorem preserve (p : Fin 3 → ℝ) (k : SymKey) :
    Set.range (symMap k ∘ conf p) = Set.range (conf p) := by
  have e : symMap k ∘ conf p = conf p ∘ perm k := funext (rows p k)
  rw [e]
  exact (perm_onto k).range_comp _
#print axioms preserve
end T20.Action
