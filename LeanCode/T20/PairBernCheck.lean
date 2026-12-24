import T20.PairBernInputs
import T20.PairTables
import CAP.Core.Force
import CAP.Core.Packed
import Mathlib.Tactic.FinCases
namespace T20.Pair.Bern
open T20.Pair

def mag (negative : Bool) (z : Int) : Nat := if negative then (-z).toNat else z.toNat
def mix (neg : Bool) (a v : Nat) : List (Nat × Int) → Nat
  | [] => 0
  | (k,z)::xs => mag neg z * a^k * v^(13-k) + mix neg a v xs
def scale (d : Nat) := 10^9*2^d
def edge (d s k : Nat) := (chord s).1*2^d+k*((chord s).2-(chord s).1)
def rep (A B D l : Nat) (neg : Bool) (base : Nat) :=
  mix neg (A+B*base) (D+D*base) (terms l)
def allFrom (p : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, j => p j && allFrom p n (j+1)

theorem from_all {p n j} (h : allFrom p n j = true) : ∀ i, j ≤ i → i < j+n → p i = true := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    intro i hl hu
    have hh := Bool.and_eq_true_iff.mp h
    by_cases eq : i=j
    · simpa [eq] using hh.1
    · exact ih hh.2 i (by omega) (by omega)

def rounded (q n d : Int) : Bool := 0<d && (q*d ≤ 2^26*n && 2^26*n < (q+1)*d)
def qdigit (col seg j : Nat) : Int := (CAP.slot 80 col (14*seg+j) : Int)-(bias:Int)
def ndigit (P M j : Nat) : Int := (CAP.slot 576 P j : Int)-(CAP.slot 576 M j:Int)

noncomputable def columnCheck (d s k l den : Nat) : Bool :=
  let A := edge d s k; let B := edge d s (k+1); let D := scale d
  rep A B D l false 1 < 2^576 && (rep A B D l true 1 < 2^576 &&
    CAP.frcN (rep A B D l false (2^576)) fun P => CAP.frcN (rep A B D l true (2^576)) fun M =>
    CAP.frcN ((tables d)[7*s+l]!) fun col =>
    allFrom (fun j => rounded (qdigit col k j) (ndigit P M j) (CAP.slot 576 den j)) 14 0)

noncomputable def segmentCheck (d s k : Nat) : Bool :=
  let A := edge d s k; let B := edge d s (k+1); let D := scale d
  rep A B D 7 false 1 < 2^576 &&
    CAP.frcN (rep A B D 7 false (2^576)) fun den => allFrom (columnCheck d s k · den) 7 0

noncomputable def flatCheck (d s : Nat) : Bool := allFrom (segmentCheck d s) (2^d) 0
end T20.Pair.Bern
