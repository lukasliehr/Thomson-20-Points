import T20.RoutingCore
import CAP.Core.Force
namespace T20.FaceQueue
open Routing
noncomputable section
def stride := 126
def topCuts := (64 <<< 8)*((2^(16*54)-1)/(2^16-1))
def put (cuts ix m : Nat) := cuts - ((bytes cuts ix 1) <<< (8*ix)) + (m <<< (8*ix))
def parseTree (graph base data stop addresses : Nat) :
    Nat → List Nat → Nat → Nat → Option Nat
  | _, [], pos, l => if pos==stop then some l else none
  | 0, _::_, _, _ => none
  | fuel+1, cuts::more, pos, l => do
    guard (pos+3 ≤ stop)
    let t := bytes data pos 1
    let a := bytes data (pos+1) 1
    let b := bytes data (pos+2) 1
    if t==0 then
      guard (a<8 && 8≤b && b≤21)
      let len := ((if a<4 then 736 else 952)*(b+2)+7)/8
      let addr := bytes addresses (stride*l) stride
      guard (bytes addr 0 4 == graph && bytes addr 4 4 == base+pos && bytes addr 16 1 == 8 <<< (a%4) &&
        bytes addr 17 1 == b && bytes addr 18 108 == cuts)
      parseTree graph base data stop addresses fuel more (pos+3+len) (l+1)
    else
      guard (t==1 && a<54 && bytes cuts (2*a) 1 < b && b < bytes cuts (2*a+1) 1)
      parseTree graph base data stop addresses fuel (put cuts (2*a) b :: put cuts (2*a+1) b ::more) (pos+3) l

def routed (b : Block) (addresses count : Nat) : Bool := Id.run do
  let mut leaf := 0
  let mut pos := 0
  for i in [0:b.size] do
    if bytes b.routes i 1 == 1 then
      let n := bytes b.faceData pos 4
      let stop := pos+4+n
      if stop>b.faceSize then return false
      match parseTree (b.first+i) b.faceStart b.faceData stop addresses n [topCuts] (pos+4) leaf with
      | none => return false
      | some l => leaf := l
      pos := stop
  return pos==b.faceSize && leaf==count

def sumWords : Nat → Nat → Int
  | 0, _ => 0
  | n+1, bits => let a : Nat := bits &&& (2^64-1)
                 (if a < 2^63 then (a:Int) else (a:Int)-2^64)+sumWords n (bits >>> 64)
def ledger (addresses books : Nat) (i : Nat) : Bool := CAP.frcN (bytes books (1824*i) 1824) fun w =>
  let claim := bytes addresses (stride*i+8) 8
  claim < 2^63 && claim*10^9 > 150881568334*2^36 && sumWords 228 w == (claim:Int)

theorem ledger_sound {a b i : Nat} (h : ledger a b i = true) :
    sumWords 228 (bytes b (1824*i) 1824) = (bytes a (stride*i+8) 8 : Int) ∧
    (bytes a (stride*i+8) 8)*10^9 > 150881568334*2^36 := by
  change (_ && _ && _)=true at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.2,h.1.2⟩
end
end T20.FaceQueue
