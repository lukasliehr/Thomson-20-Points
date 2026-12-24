import T20.PairUnit
import Init.Data.Range.Lemmas
import Init.Data.List.Monadic
namespace T20.FaceQueue
open T20.Pair
noncomputable section
def centeredSlot (m i j : Nat) : Nat := CAP.frcN (adj m i) fun a => CAP.frcN (adj m j) fun b =>
  if a.testBit j then 0 else CAP.frcN (a &&& b) fun c =>
  if c != 0 then
    let count : Nat := Id.run do
      let mut u := 0
      for t in [0:20] do
        if c.testBit t then u := u+1
      return u
    (if reach m c &&& c != 0 then 5 else 1) + min 4 count
  else CAP.frcN (reach m a) fun u =>
    if u &&& b != 0 then 1 else if u &&& reach m b != 0 then 10 else 11

private theorem frcE {α} (z : Nat) (k : Nat → α) : CAP.frcN z k = k z := rfl
def eagerFold (f : Nat → Nat → Nat) : List Nat → Nat → Nat
  | [],x => x
  | t::ts,x => CAP.frcN (f x t) (eagerFold f ts)
theorem eagerFold_eq (f : Nat → Nat → Nat) (ts : List Nat) (x : Nat) : eagerFold f ts x = ts.foldl f x := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih => simpa only [eagerFold,frcE,List.foldl_cons] using ih (f x t)
def jump (m v : Nat) := eagerFold (fun s j => if v.testBit j then s ||| adj m j else s) (List.range' 0 20) 0
def count20 (v : Nat) := eagerFold (fun s j => if v.testBit j then s+1 else s) (List.range' 0 20) 0
def quickSlot (m i j : Nat) : Nat := CAP.frcN (adj m i) fun a => CAP.frcN (adj m j) fun b =>
  if a.testBit j then 0 else CAP.frcN (a &&& b) fun c =>
  if c != 0 then (if jump m c &&& c != 0 then 5 else 1) + min 4 (count20 c)
  else CAP.frcN (jump m a) fun u =>
    if u &&& b != 0 then 1 else if u &&& jump m b != 0 then 10 else 11

private theorem frc_eq {α} (z : Nat) (k : Nat → α) : CAP.frcN z k = k z := rfl
theorem centeredSlot_eq (m i j : Nat) : centeredSlot m i j = Pair.slot m i j := by
  simp only [centeredSlot,frc_eq,Pair.slot]
  split <;> rfl
private theorem mergeYield (b : Bool) (x y : Nat) :
    (if b then (pure (.yield x) : Id (ForInStep Nat)) else pure (.yield y)) = pure (.yield (if b then x else y)) := by cases b <;> rfl
set_option maxHeartbeats 4000000 in
theorem jump_eq (m v : Nat) : jump m v = reach m v := by
  unfold reach jump
  rw [eagerFold_eq]
  simp only [mergeYield,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  rfl
set_option maxHeartbeats 4000000 in
theorem quickSlot_eq (m i j : Nat) : quickSlot m i j = Pair.slot m i j := by
  rw [← centeredSlot_eq]
  simp only [quickSlot,centeredSlot,frcE,jump_eq,count20,eagerFold_eq]
  simp only [mergeYield,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  split <;> first | rfl | split <;> rfl
end
end T20.FaceQueue
