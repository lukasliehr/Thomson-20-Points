import T20.RoutingInput
import CAP.Core.Force
import CAP.Enum.ListSound
namespace T20.Rank.Access
noncomputable section
def u8 (w j : Nat) := (w >>> (8*j)) &&& 255
def u16 (w j : Nat) := (w >>> (16*j)) &&& 65535
def u32 (w j : Nat) := (w >>> (32*j)) &&& 4294967295
def contains (caps needed : Nat) := (caps &&& needed)==needed
structure Slab where
  parents : Nat
  reached : Nat
  angles : Nat
  diheds : Nat
def child (j k c : Nat) := ((c%2)*128 + (2*j+(c/2)%2))*128 + (2*k+c/4)
def allowed (word : Nat) := word.testBit 18
def ang (word : Nat) := word &&& 63
def dih (word : Nat) := (word >>> 6) &&& 4095
def okAt (b : Slab) (j k : Nat) := CAP.frcN (u32 b.parents (64*j+k)) fun w =>
  if allowed w then CAP.Enum.allBelow (fun c => CAP.frcN (child j k c) fun t =>
    CAP.frcN (u8 b.reached t) fun v => v.testBit 0 &&
      (if v.testBit 1 then contains (u8 b.angles t) (ang w) && contains (u16 b.diheds t) (dih w) else true)) 8
  else true
def checkSlab (b : Slab) := CAP.Enum.allBelow (fun j => CAP.Enum.allBelow (fun k => okAt b j k) 64) 64
end
end T20.Rank.Access
