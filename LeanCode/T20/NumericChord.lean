import T20.NumericEnergy
import T20.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace T20.Numeric
open Finset
open scoped BigOperators
private theorem addReal (x y : Value) : (x.add y).real = x.real + y.real := rfl

theorem foldReal (n : ℕ) (f : ℕ → Value) (a : Value) :
    ((List.range n).foldl (fun b i => b.add (f i)) a).real = a.real + ∑ i ∈ range n, (f i).real := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil, addReal, ih, sum_range_succ, add_assoc]

private theorem tailSum (f : ℕ → ℝ) (i : ℕ) (hi : i < 20) :
    (∑ k ∈ range (19-i), f (i+k+1)) = ∑ j : Fin 20, if i < j.val then f j.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if i < j then f j else 0)]
  have hn : i+1+(19-i) = 20 := by omega
  conv_rhs => rw [← hn, sum_range_add]
  have hz : (∑ j ∈ range (i+1), if i < j then f j else 0) = 0 :=
    sum_eq_zero fun j hj => if_neg (by have := mem_range.mp hj; omega)
  rw [hz, zero_add]
  exact sum_congr rfl fun k _ => by rw [if_pos (by omega)]; congr 1 <;> omega

theorem orderedSum (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range 19, ∑ k ∈ range (19-i), f i (i+k+1)) =
      ∑ i : Fin 20, ∑ j : Fin 20, if i < j then f i.val j.val else 0 := by
  change _ = ∑ i : Fin 20, ∑ j : Fin 20, if i.val < j.val then f i.val j.val else 0
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin 20, if i < j.val then f i j.val else 0)]
  conv_rhs => rw [show 20 = 19+1 by decide, sum_range_succ]
  have hz : (∑ j : Fin 20, if 19 < j.val then f 19 j.val else 0) = 0 :=
    sum_eq_zero fun j _ => if_neg (by omega)
  rw [hz,add_zero]
  exact sum_congr rfl fun i hi => tailSum _ i (by have := mem_range.mp hi; omega)

noncomputable def vec (v : V3) : EuclideanSpace ℝ (Fin 3) := !₂[v.1.real,v.2.1.real,v.2.2.real]

theorem realGram (a b : V3) : (gram a b).real = inner ℝ (vec a) (vec b) := by
  simp [vec, gram, Value.add, Value.mul, PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply] <;> ring

theorem totalChord (p : Fin 3 → Value) (hn : ∀ i : Fin 20, ‖vec (rows p i.val)‖ = 1) :
    (totalEnergy p).real = ∑ i : Fin 20, ∑ j : Fin 20, if i < j then (‖vec (rows p i.val) - vec (rows p j.val)‖)⁻¹ else 0 := by
  have hs : (totalEnergy p).real = ∑ i ∈ range 19, ∑ k ∈ range (19-i), (charge p i (i+k+1)).real := by
    simp [totalEnergy, rowEnergy,foldReal,Value.nat]
  rw [hs, orderedSum (fun i j => (charge p i j).real)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i < j <;> simp only [hij, if_true, if_false]
  · change (Real.sqrt (2-2*(gram (rows p i.val) (rows p j.val)).real))⁻¹ = _
    have he := norm_sub_sq_real (vec (rows p i.val)) (vec (rows p j.val))
    rw [hn i,hn j,← realGram] at he
    have hsq : 2-2*(gram (rows p i.val) (rows p j.val)).real = ‖vec (rows p i.val)-vec (rows p j.val)‖^2 := by linarith
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]

#print axioms totalChord
end T20.Numeric
