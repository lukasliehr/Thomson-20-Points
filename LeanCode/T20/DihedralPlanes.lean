import T20.DihedralScalar
import T20.RoutingInput
import CAP.Core.Force
import CAP.Enum.ListSound
namespace T20.Dihedral.Planes
open Scalar
noncomputable section
def signed (v off : Nat) : Int := let z := (v >>> (32*off)) &&& 4294967295
  if z<2147483648 then z else (z:ℤ)-4294967296
def chunk (p index size : Nat) := (p >>> (index*32*size)) &&& ((1 <<< (32*size))-1)

def rank {α} (x : ℤ) (k : ℤ → α) : α := match x with
  | .ofNat z => CAP.frcN z fun j => k (.ofNat j)
  | .negSucc z => CAP.frcN z fun j => k (.negSucc j)
def fixed {α} (u : Scalar.Axis) (k : Scalar.Axis → α) := rank u.low fun a => rank u.high fun b => rank u.radius fun f => k ⟨a,b,f⟩
def cols (m base : Nat) (x y z : Scalar.Axis) (row : Nat) :=
  (check m 1 x y z (signed row base) && check m 3 x y z (signed row (base+1))) &&
    (check m 5 x y z (signed row (base+2)) && check m 7 x y z (signed row (base+3)))
def cell (m row : Nat) (x y z : Scalar.Axis) : Bool := if signed row 0 < 0 then true else
  cols m 7 x y z row && cols m 11 y z x row && cols m 15 z x y row
def plane (m i blob : Nat) := CAP.frcN blob fun data => fixed (axis m i) fun x =>
  CAP.Enum.allBelow (fun j => fixed (axis m j) fun y => CAP.frcN (chunk data j (19*(4*m))) fun row =>
    CAP.Enum.allBelow (fun k => CAP.frcN (chunk row k 19) fun word => fixed (axis m k) fun z => cell m word x y z) (4*m)) (4*m)

def nodeCut (m i j k n : Nat) (raw : Int) :=
  let d := (1000000*m:ℤ); let x : ℤ := knot m i; let y : ℤ := knot m j; let z : ℤ := knot m k
  let a := 2^24*(d+x-y-z)*(778000*m-x)^n
  let b := raw*(504392*(m:ℤ))^n
  let g := (2*d-2*y)*(2*d-2*z)
  decide (0<2*d-2*y ∧ 0<2*d-2*z ∧ (if 0≤a then 0≤b ∧ a*a≤b*b*g else 0≤b ∨ b*b*g≤a*a))
def pointCols (m i j k base word : Nat) :=
  (nodeCut m i j k 1 (signed word base) && nodeCut m i j k 3 (signed word (base+1))) &&
  (nodeCut m i j k 5 (signed word (base+2)) && nodeCut m i j k 7 (signed word (base+3)))
def point (m i j k word : Nat) :=
  pointCols m i j k 4 word && pointCols m j k i 8 word && pointCols m k i j 12 word
def nodes (m i blob : Nat) := CAP.frcN blob fun data =>
  CAP.Enum.allBelow (fun j => CAP.frcN (chunk data j (16*(4*m+1))) fun row =>
    CAP.Enum.allBelow (fun k => CAP.frcN (chunk row k 16) fun word => point m i j k word) (4*m+1)) (4*m+1)
end
end T20.Dihedral.Planes
