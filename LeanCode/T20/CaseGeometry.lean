import T20.PairBernInputs
import T20.PairKernel
import T20.Model
import T20.TwoFace
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Defs.Basic

namespace T20.CaseGeometry
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

abbrev Label := Fin 20
def product (Y : Label → V) (i j : Label) : ℝ := inner ℝ (Y i) (Y j)
def adjacent (m : ℕ) (i j : Label) : Bool := (T20.Pair.adj m i.val).testBit j.val
def triangle (m : ℕ) (i j k : Label) : Prop :=
  i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ adjacent m i j = true ∧ adjacent m j k = true ∧ adjacent m k i = true
instance (m) (i j k) : Decidable (triangle m i j k) := by unfold triangle; infer_instance
def faces (m : ℕ) : Finset (Finset Label) :=
  (Finset.univ.powersetCard 3).filter fun s => ∀ i ∈ s, ∀ j ∈ s, i ≠ j → adjacent m i j = true
def geomCell (Y : Label → V) (s : Finset Label) : Set V := convexHull ℝ (Y '' (s : Set Label))
def pairDomains (m : ℕ) (Y : Label → V) : Prop :=
  ∀ i j : Label, i < j →
    let bounds := T20.Pair.Bern.productBand (T20.Pair.slot m i.val j.val)
    (bounds.1:ℝ) ≤ product Y i j ∧ product Y i j ≤ (bounds.2:ℝ)
def angle (u v w : ℝ) := Real.arccos ((u-v*w)/Real.sqrt ((1-v^2)*(1-w^2)))
def supportPoly (u v w h : ℝ) := 1-u^2-v^2-w^2+2*u*v*w-(2*h^2/(1-h^2))*(1-u)*(1-v)*(1-w)

/-- A labelled triangulation of the actual convex hull, with the geometric
conclusions used by the finite comparisons in sections 12–20. -/
structure Hull (m : ℕ) (Y : Label → V) : Prop where
  symmetric : ∀ i j, adjacent m i j = adjacent m j i
  loopless : ∀ i, adjacent m i i = false
  boundary : frontier (convexHull ℝ (Set.range Y)) = ⋃ s ∈ faces m, geomCell Y s
  intersections : ∀ s ∈ faces m, ∀ t ∈ faces m,
    geomCell Y s ∩ geomCell Y t = geomCell Y (s ∩ t)
  support : ∀ s ∈ faces m, ∃ (n : V) (height : ℝ), ‖n‖=1 ∧ 0.805 < height ∧
    (∀ i ∈ s, inner ℝ n (Y i) = height) ∧ ∀ i, inner ℝ n (Y i) ≤ height
  twoIncidences : ∀ i j, adjacent m i j = true →
    ((univ : Finset Label).filter fun k => triangle m i j k).card = 2
  nonedgeHigh : ∀ i j, i ≠ j → adjacent m i j = false → 0.425 < product Y i j →
    ∃ x y, triangle m x y i ∧ triangle m x y j ∧ product Y x y < 0.425
  atMostOneWeak : ∀ i j k, triangle m i j k →
    ¬(product Y i j < 0.425 ∧ product Y i k < 0.425)
  supportNonnegative : ∀ i j k, triangle m i j k →
    0 ≤ supportPoly (product Y j k) (product Y i k) (product Y i j) 0.805
  angles : ∀ i, (∑ j, ∑ k, if j < k ∧ triangle m i j k then
    angle (product Y j k) (product Y i j) (product Y i k) else 0) = 2*Real.pi
  opposite : ∀ i j k l, k ≠ l → triangle m i j k → triangle m i j l →
    0 ≤ T20.TwoFace.chi (product Y i j) (product Y i k) (product Y j k)
      + T20.TwoFace.chi (product Y i j) (product Y i l) (product Y j l)
  pairs : pairDomains m Y

end
end T20.CaseGeometry
