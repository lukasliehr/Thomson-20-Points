import T20.Independent12.QuickWalk
import T20.FacePlanRay
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

def axisFits (c : Cuts) (s : ℕ) (p : Position) (a : Axis) (q : Bin) :=
  let x := origin p a * 8 + q.val
  decide (2*c.low a < (x+1)*s ∧ x*s < 2*c.high a)

def band (c : Cuts) (s : ℕ) (p : Position) (a : Axis) :=
  rangeOr (fun k =>
    let q := Fin.ofNat 8 k
    if axisFits c s p a q then bits a q else 0) 8

theorem band_in {c : Cuts} {s : ℕ} {p : Position} {a : Axis} {j : Lane}
    (fits : axisFits c s p a (index j a) = true) :
    (band c s p a).testBit j.val = true := by
  have one (F : ℕ → ℕ) (n k : ℕ) (h : k < n) (bit : (F k).testBit j.val = true) :
      (rangeOr F n).testBit j.val = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [rangeOr,Nat.testBit_or,Bool.or_eq_true_iff]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt|eq
      · exact Or.inl (ih lt)
      · exact Or.inr (eq ▸ bit)
  unfold band
  apply one _ 8 _ (index j a).isLt
  have e : Fin.ofNat 8 (index j a).val = index j a := Fin.ext (Nat.mod_eq_of_lt (index j a).isLt)
  simp only [e,fits,if_true,bits_at,decide_true]

structure Flags where
  ready : Nat
  divide : Nat

abbrev Atlas := Nat → Position → Flags

def work (need : ℕ) (c : Cuts) (s : ℕ) (p : Position) :=
  need &&& band c s p 0 &&& band c s p 1 &&& band c s p 2

def contained (x y : ℕ) := x &&& y == x

theorem contained_bit {x y k : ℕ} (h : contained x y = true) (a : x.testBit k = true) :
    y.testBit k = true := by
  have e : x &&& y = x := beq_iff_eq.mp h
  have eq := congrArg (fun m : ℕ => m.testBit k) e
  simpa [Nat.testBit_and,a] using eq

def walk (c : Cuts) (M : Atlas) : Nat → Nat → Position → Nat → Bool
  | 0,d,p,need => need == 0 ||
      contained (work need c 1 p) (M d p).ready
  | k+1,d,p,need =>
    need == 0 ||
    (let live := work need c (2^(k+1)) p
     live == 0 ||
     let v := M d p
     contained live (v.ready ||| v.divide) &&
       (v.divide == 0 || FaceEnum.all (fun o =>
         walk c M k (d+1) (nextPos p o) (QuickWalk.next v.divide o))))

def Legal (c : Cuts) (d : Nat) (p : Position) (j : Lane) :=
  ∀ a, axisFits c (2^(4-d)) p a (index j a) = true

theorem work_bit {c d p j need} (h : Legal c d p j) (v : Nat.testBit need j.val = true) :
    (work need c (2^(4-d)) p).testBit j.val = true := by
  simp only [work,Nat.testBit_and,v,band_in (h 0),band_in (h 1),band_in (h 2),Bool.and_true]

#print axioms work_bit
end
end T20.Rank.Traverse
