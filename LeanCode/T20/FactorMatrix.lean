import T20.FactorDot
namespace T20.FactorDot
open Finset
noncomputable section

structure Prepared where
  fwd : Nat
  rev : Nat
  sum : Nat
  dots : Nat
  deriving Inhabited

def rowOK (n x : Nat) (p : Prepared) := n > 0 && n ≤ 96 &&
  p.fwd == widened n x && p.rev == reversed n x && p.sum == total n x

def proposed (P : Array Prepared) (i j : Nat) : ℤ := Octa.sdig 80 P[i]!.dots j

def cellOK (P : Array Prepared) (n i j : Nat) :=
  proposed P i j == packedDot n P[i]!.fwd P[j]!.rev P[i]!.sum P[j]!.sum

def check (A : Array Nat) (n : Nat) (P : Array Prepared) :=
  A.size == P.size && (List.range A.size).all fun i =>
    rowOK n A[i]! P[i]! && (List.range A.size).all fun j => cellOK P n i j

theorem check_sound {A P n} (h : check A n P=true) (i j : Nat) (hi : i<A.size) (hj : j<A.size) :
    proposed P i j = ∑ c ∈ range n,Octa.sdig 32 A[i]! c * Octa.sdig 32 A[j]! c := by
  have br := (Bool.and_eq_true_iff.mp h).2
  obtain ⟨r1,cells⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp br i (List.mem_range.mpr hi))
  have r2 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp br j (List.mem_range.mpr hj))).1
  simp only [rowOK,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at r1 r2
  have ok := beq_iff_eq.mp (List.all_eq_true.mp cells j (List.mem_range.mpr hj))
  rw [ok,r1.1.1.2,r2.1.2,r1.2,r2.2]
  exact dot_sound r1.1.1.1.1 r1.1.1.1.2

end
end T20.FactorDot
