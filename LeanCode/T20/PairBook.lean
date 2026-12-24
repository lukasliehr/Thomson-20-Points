import T20.PairKernel
import T20.RoutingRows

namespace T20.Pair
open T20.Routing
structure Book where
  entry : Addressed
  ordinals : Nat
  fees : Nat

def packedFee (b : Book) (i : Nat) := bytes b.fees (1520 * bytes b.ordinals (2*i) 2) 1520

def replayAt (tables : Nat → Array Nat) (a : Book) (i : Nat) : Bool :=
  let b := a.entry.block
  if bytes b.routes i 1 != 0 then true else
    let p := pos a.entry.pairOffsets i
    let q := pos a.entry.pairOffsets (i+1)
    let h := bytes b.pairData p 1
    checkGraph (bytes b.masks (80*i) 80) (h/16) (h%16) (bytes b.pairData (p+1) (q-p-1))
      (tables (h/16)) (packedFee a i)

def Run (t : Nat → Array Nat) (a : Book) (l h : Nat) := ∀ i, l ≤ i → i<h → replayAt t a i = true

def testRun (t : Nat → Array Nat) (a : Book) (l n : Nat) : Bool := (List.range n).all fun j => replayAt t a (l+j)

theorem fromTest {t a l n} (h : testRun t a l n = true) : Run t a l (l+n) := by
  intro i hlo hhi
  have hx := List.all_eq_true.mp h (i-l) (List.mem_range.mpr (by omega))
  rwa [show l+(i-l)=i by omega] at hx

theorem unionRun {t a l m u} (h : Run t a l m) (g : Run t a m u) : Run t a l u := by
  intro i hl hu
  by_cases hm : i<m
  · exact h i hl hm
  · exact g i (by omega) hu

def Ledger (t : Nat → Array Nat) (bs : List Book) := ∀ b ∈ bs, Run t b 0 b.entry.block.size

theorem consBook {t b bs} (h : Run t b 0 b.entry.block.size) (g : Ledger t bs) : Ledger t (b::bs) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hm
  · exact h
  · exact g _ hm

theorem emptyBooks (t) : Ledger t [] := by simp [Ledger]
end T20.Pair
