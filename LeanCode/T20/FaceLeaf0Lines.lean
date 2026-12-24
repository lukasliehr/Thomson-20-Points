import T20.FaceLeaf0Book
import T20.FaceLeaf0LineData
import T20.FacePilot16

namespace T20.FaceLeaf0
noncomputable section
open FacePilot (signed total)
abbrev Axis := Fin 3
abbrev Facet := Fin 36
abbrev Knot := Fin 24
def factor (f : Facet) (a : Axis) (k : Nat) := signed (Lines.coeffs f) 64 (11*a.val+k)
def bern (f : Facet) (a : Axis) (x : Knot) (b : Nat) := signed (Lines.bern f) 64 ((24*a.val+x.val)*7+b)
def line (f : Facet) (a : Axis) (x : Knot) (hi : Bool) := signed (Lines.lines f) 64 ((24*a.val+x.val)*2+hi.toNat)
def mu (f : Facet) (a : Axis) := signed (Lines.angles f) 64 a.val
def lam (f : Facet) (k : Fin 12) := signed (Lines.angles f) 64 (3+k.val)
def opposite (f : Facet) (a : Axis) := let i := vertex f ((a.val+1)%3); let j := vertex f ((a.val+2)%3); Pair.rankOf (min i j) (max i j)
def leg (x : Knot) := if h : x.val < 8 then FacePilot.Data.leg ⟨x.val,h⟩ else FacePilot16.Data.leg ⟨x.val-8,by omega⟩
def computed (f : Facet) (a : Axis) (x : Knot) (b : Nat) :=
  let v := factor f a
  let loss := 6*(2:ℤ)^26 - total (fun k => min 0 (v k)) 11
  (total (fun k => signed (leg x) 64 (11*b+k)*v k) 11-loss)/262144
def adjust (f : Facet) (a : Axis) (x : Knot) := (List.range 5).foldl (fun s q =>
  let k := q+1; let g := bern f a x
  min s ((6*g k-((6-k:Nat):ℤ)*g 0-(k:ℤ)*g 6)/6)) (0:ℤ)
def certLines (f : Facet) := ∀ (a : Axis) (x : Knot), (∀ k : Fin 7, bern f a x k = computed f a x k) ∧
    ∀ b : Bool, line f a x b = bern f a x (if b then 6 else 0)+adjust f a x
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem oriented : ∀ (f : Facet) (a : Axis), mu f a = X (500+vertex f a) ∧
    (∀ k : Fin 7, factor f a k = coeff (opposite f a) k) ∧
    (∀ k : Fin 4, factor f a (7+k.val) = (if side f a=0 then -1 else 1)*X (520+4*edgeId f a+k.val)) ∧
    total (fun k => |factor f a k|) 11 ≤ 12*(2:ℤ)^28 := by decide +kernel
theorem dihedral : ∀ (f : Facet) (k : Fin 12), lam f k = X (736+4*edgeId f (k.val/4)+k.val%4) ∧
    0 ≤ lam f k ∧ lam f k ≤ 2^26 := by decide +kernel
end
end T20.FaceLeaf0
