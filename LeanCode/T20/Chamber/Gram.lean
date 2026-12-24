import T20.Chamber.Columns
import T20.Chamber.Dot
namespace T20.Chamber.Price
open CaseGeometry TerminalChebyshev Finset
noncomputable section

structure ProductTable where
  n : Nat
  inputs : Array Nat
  rows : Array Dot.Prepared
  good : Dot.check inputs n rows = true

structure Bank where
  tab : Label → Fin 6 → ProductTable
  lookup : Label → Fin 6 → Label → Fin 6 → Nat

namespace Bank

def Valid (B : Bank) (D : Matrices) := ∀ i k,
  let m := B.tab i k
  m.n = D.cols i k ∧ ∀ j a, let v := B.lookup i k j a
    v < m.inputs.size ∧ m.inputs[v]! = D.features i k j a

def gram (B : Bank) (i : Label) (k : Fin 6) (j l : Label) (a b : Fin 6) :=
  Dot.proposed (B.tab i k).rows (B.lookup i k j a) (B.lookup i k l b)

def value (B : Bank) (i : Label) (k : Fin 6) (j l : Label) (x y : ℝ) :=
  ∑ a : Fin 6, ∑ b : Fin 6, ((B.gram i k j l a b:ℝ)/2^92)*mode a.val x*mode b.val y

theorem paired {B : Bank} {D : Matrices} (h : B.Valid D) (i : Label) (k : Fin 6)
    (j l : Label) (a b : Fin 6) :
    B.gram i k j l a b =
      ∑ c ∈ range (D.cols i k),
        Octa.sdig 64 (D.features i k j a) c * Octa.sdig 64 (D.features i k l b) c := by
  have v := h i k
  have ka := v.2 j a
  have kb := v.2 l b
  dsimp only at ka kb
  rw [gram,Dot.check_sound (B.tab i k).good _ _ ka.1 kb.1,ka.2,kb.2,v.1]

theorem real_value {B : Bank} {D : Matrices} (h : B.Valid D) (i : Label) (k : Fin 6)
    (j l : Label) (x y : ℝ) :
    B.value i k j l x y =
      ∑ c ∈ range (D.cols i k),D.beta i k j c x * D.beta i k l c y := by
  unfold value Matrices.beta
  simp only [paired h,Int.cast_sum,Int.cast_mul,sum_div,sum_mul,mul_sum]
  conv_rhs => arg 2; ext c; rw [sum_comm]
  rw [sum_comm (s:=range (D.cols i k))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  ring

#print axioms real_value
end Bank
end
end T20.Chamber.Price
