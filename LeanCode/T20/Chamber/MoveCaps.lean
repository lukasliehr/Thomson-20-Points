import T20.Chamber.MoveTracking
import T20.Chamber.MoveSides
namespace T20.Chamber.Move.Local
open Finset CaseGeometry Tile FaceBinning
open T20.Rank.Tile (Knot Controls Scale weights knotOf point possible Estimates checkLine subindex)
open T20.Rank.Bulk (Pays)
noncomputable section

open T20.Rank.Bulk (here slot slot_index)
open T20.Rank.Traverse (upto upto_at)
open FaceTile

def stopPair (d x y : ℕ) : Bool :=
  if d=2 then decide (31≤x ∧ 31≤y)
  else if d=3 then decide ((61≤x ∧ 63≤y) ∨ (62≤x ∧ 62≤y) ∨ (63≤x ∧ 61≤y))
  else false

def above (p : Position) (a : A) (k : ℕ) :=
  (2^512-1) ^^^ upto a (k-FacePlan.origin p a*8)

theorem above_at (p : Position) (a : A) (k : ℕ) (j : Lane) :
    (above p a k).testBit j.val = decide (k ≤ cubeIndex p j a) := by
  simp only [above,Nat.testBit_xor,upto_at,Nat.testBit_two_pow_sub_one,
    decide_eq_true j.isLt,Bool.true_xor]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  unfold cubeIndex FacePlan.origin
  omega

def forbidden (d : ℕ) (p : Position) (a b : A) :=
  if d=2 then above p a 31 &&& above p b 31 else
  if d=3 then (above p a 61 &&& above p b 63) ||| (above p a 62 &&& above p b 62) |||
     (above p a 63 &&& above p b 61)
  else 0

def reject (d : ℕ) (p : Position) :=
  forbidden d p 0 1 ||| forbidden d p 0 2 ||| forbidden d p 1 2

theorem forbidden_at (d : ℕ) (p : Position) (a b : A) (j : Lane) :
    (forbidden d p a b).testBit j.val = stopPair d (cubeIndex p j a) (cubeIndex p j b) := by
  unfold forbidden stopPair
  split_ifs <;> simp [Nat.testBit_or,Nat.testBit_and,above_at,Bool.or_assoc]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cap_index : ∀ (v : Level) (x y : Fin 64),
    x.val < 4*sub v → y.val < 4*sub v → stopPair v.val x.val y.val = true →
      (153:ℚ)/100 ≤ qk (sub v) x.val + qk (sub v) y.val := by
  decide +kernel

#print axioms cap_index
end
end T20.Chamber.Move.Local
