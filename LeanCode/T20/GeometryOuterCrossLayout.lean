import T20.GeometryOuterCrossData
import T20.GeometryOuterCrossMarked
import T20.GeometryValRoots
import T20.SepBernBox
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-! The two marked diagonals use labels (0,1) and (2,3). -/
open Finset T20.Inner
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Crossing
open T20.Separation T20.GeometryDiagonal
open Edge Kind Site

def vertex (i : Label) : Site := if i.val < 4 then A else B

def edge (i j : Label) : Edge :=
  if i.val < 4 then
    if j.val < 4 then if i.val / 2 = j.val / 2 then D else S
    else Edge.X
  else if j.val < 4 then Edge.X else Y

def triangle (i j k : Label) : Kind :=
  let x := edge i j
  let y := edge i k
  let z := edge j k
  if x = Y ∨ y = Y ∨ z = Y then
    if x = Y ∧ y = Y ∧ z = Y then YYY else XXY
  else if x = Edge.X ∨ y = Edge.X ∨ z = Edge.X then
    if x = D ∨ y = D ∨ z = D then DXX else SXX
  else SSD

def Ordered (i j k : Label) : Prop :=
  tags (triangle i j k) = (edge i j,edge i k,edge j k) ∧
  sites (triangle i j k) = (vertex i,vertex k,vertex j)

instance (i j k : Label) : Decidable (Ordered i j k) := by unfold Ordered; infer_instance

def span (p : Edge) : T20.Bern.Span := ⟨lo p,hi p⟩

theorem edge_symm (i j : Label) : edge i j = edge j i :=
  (by decide +kernel : ∀ u v : Label, edge u v = edge v u) i j

theorem ends_order {i j : Label} (h : i < j) : ends (edge i j) = (vertex i,vertex j) :=
  (by decide +kernel : ∀ i j : Label, i < j → ends (edge i j) = (vertex i,vertex j)) i j h

set_option maxHeartbeats 3000000 in
theorem ordered_cases {i j k : Label} (h : i < j) (h' : j < k) :
    Ordered i j k ∨ Ordered k i j :=
  (by decide +kernel : ∀ i j k : Label, i < j → j < k →
    Ordered i j k ∨ Ordered k i j) i j k h h'

set_option maxHeartbeats 3000000 in
theorem triangle_rotate (i j k : Label) : triangle i j k = triangle k i j :=
  (by decide +kernel : ∀ i j k : Label, triangle i j k = triangle k i j) i j k

set_option maxHeartbeats 3000000 in
theorem triangle_swap (i j k : Label) : triangle i j k = triangle j i k :=
  (by decide +kernel : ∀ i j k : Label, triangle i j k = triangle j i k) i j k

def tally (f : Label → ℕ) := ((List.finRange 20).map f).sum

theorem tally_eq (f : Label → ℕ) : tally f = ∑ k, f k := by
  simpa only [tally, List.toFinset_finRange] using
    (List.sum_toFinset f (List.nodup_finRange 20)).symm

def hit (t v : Kind) : ℕ := if t=v then 1 else 0

def inc (i j : Label) (t : Kind) :=
  tally (fun k => if i ≠ k ∧ j ≠ k then hit (triangle i j k) t else 0)

def totals (t : Kind) :=
  tally (fun i => tally (fun j => tally (fun k =>
    if i < j ∧ j < k then hit (triangle i j k) t else 0)))

def sizes : Kind → ℕ
  | SSD => 4
  | SXX => 64
  | DXX => 32
  | XXY => 480
  | YYY => 560

set_option maxHeartbeats 4000000 in
theorem inc_eq {i j : Label} (h : i < j) (t : Kind) :
    inc i j t = multiplicity (edge i j) t := by
  revert i j
  cases t <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem totals_eq (t : Kind) : totals t = sizes t := by
  cases t <;> decide +kernel

def weighted5 (a : Kind → ℕ) (f : Kind → ℝ) :=
  (a SSD:ℝ)*f SSD + (a SXX:ℝ)*f SXX + (a DXX:ℝ)*f DXX + (a XXY:ℝ)*f XXY + (a YYY:ℝ)*f YYY

theorem weighted_hit (f : Kind → ℝ) (t : Kind) :
    f t = weighted5 (hit t) f := by cases t <;> simp [weighted5,hit]

theorem weighted_sum (a : Label → Kind → ℕ) (f : Kind → ℝ) :
    (∑ i, weighted5 (a i) f) = weighted5 (fun t => tally (fun i => a i t)) f := by
  simp only [weighted5,tally_eq,sum_add_distrib,Nat.cast_sum,sum_mul]

theorem share_count (f : Kind → ℝ) {i j : Label} (h : i < j) :
    (∑ k, if i ≠ k ∧ j ≠ k then f (triangle i j k) else 0) =
      weighted5 (multiplicity (edge i j)) f := by
  have he : multiplicity (edge i j) = inc i j := funext fun t => (inc_eq h t).symm
  exact
    have he' (k : Label) : (if i ≠ k ∧ j ≠ k then f (triangle i j k) else 0) =
        weighted5 (fun t => if i ≠ k ∧ j ≠ k then hit (triangle i j k) t else 0) f :=
      if hh : i ≠ k ∧ j ≠ k then by simpa [hh] using weighted_hit f (triangle i j k)
      else by simp [hh,weighted5]
    (sum_congr rfl fun k _ => he' k).trans
      ((weighted_sum _ f).trans (congrArg (fun g => weighted5 g f) he.symm))

theorem triple_count (f : Kind → ℝ) :
    triples (fun i j k => f (triangle i j k)) = weighted5 sizes f := by
  have he : sizes = totals := funext fun t => (totals_eq t).symm
  have h (i j k : Label) : (if i < j ∧ j < k then f (triangle i j k) else 0) =
      weighted5 (fun t => if i < j ∧ j < k then hit (triangle i j k) t else 0) f :=
    if hh : i < j ∧ j < k then by simpa [hh] using weighted_hit f (triangle i j k)
    else by simp [hh,weighted5]
  simp only [triples,h,weighted_sum,he]
  rfl

end T20.Crossing
