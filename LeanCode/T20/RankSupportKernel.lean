import CAP.Enum.Kernel
import CAP.Core.Force
import CAP.Core.Packed

namespace T20.RankSupport
open CAP
noncomputable section

def segmentEnd : Nat → Nat
  | 0 => 273608 | 1 => 425000 | 2 => 560000 | 3 => 675000 | _ => 778000
def knot (i : Nat) := 32*segmentEnd (i/32) + (i%32)*(segmentEnd (i/32+1)-segmentEnd (i/32))
def D : Int := 32000000
def poly (x y z : Int) := 14079*(D^3-D*(x^2+y^2+z^2)+2*x*y*z)-51842*(D-x)*(D-y)*(D-z)
def delta (i : Nat) : Int := ((knot (i+1):Int)-(knot i:Int))^2
def atEnd (i : Nat) (b : Bool) : Int := knot (if b then i+1 else i)
def word (raw index : Nat) : Int :=
  let v : Nat := (raw >>> (32*index)) &&& (2^32-1)
  if v < 2^31 then v else (v:Int)-2^32
def node (i j k row : Nat) : Bool :=
  decide (poly (knot i) (knot j) (knot k)*2^24 ≤ word row (k*16+3)*(14079*D^3))
def cell (i j k raw : Nat) : Bool :=
  let w := delta i+delta j+delta k
  let err := word raw ((j*128+k)*19)
  if err<0 then
    (decide (i < 32 ∧ j < 32) || decide (j < 32 ∧ k < 32) || decide (k < 32 ∧ i < 32)) ||
    Enum.allBelow (fun c => decide (4*poly (atEnd i (c.testBit 0)) (atEnd j (c.testBit 1))
      (atEnd k (c.testBit 2)) + 14079*D*w < 0)) 8
  else decide (w*2^24 ≤ err*(4*D^2))

def run (n flags j raw : Nat) (f : Nat → Nat → Bool) :=
  frcN (slot (8*n) flags j) fun bits =>
    if bits=0 then true else frcN raw fun r =>
      Enum.allBelow (fun k => !bits.testBit (8*k) || f k r) n
end
end T20.RankSupport
