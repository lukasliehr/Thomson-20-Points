import CAP.Core.Force
import CAP.Core.Packed
import CAP.Enum.ListSound
namespace T20.PackedCensus
open CAP
noncomputable section

def mask24 := CAP.ones 24 20
def spread (m : Nat) := (m * CAP.ones 23 20) &&& mask24
def crossWord (m b : Nat) := (m <<< (24*b)) ||| (spread m <<< b)
def eraseWord (g mask : Nat) := g ^^^ (g &&& mask)
def cutWord (g center fresh moved near : Nat) :=
  (eraseWord g (crossWord moved center ||| crossWord 1048575 fresh)) ||| crossWord near fresh
def cols24 (g a b : Nat) :=
  frcN (((g >>> a) ^^^ (g >>> b)) &&& mask24) fun d => g ^^^ ((d <<< a) ^^^ (d <<< b))
def rows24 (g a b : Nat) :=
  frcN (((g >>> (24*a)) ^^^ (g >>> (24*b))) &&& 1048575) fun d =>
    g ^^^ ((d <<< (24*a)) ^^^ (d <<< (24*b)))
def transpose (g a b : Nat) := frcN (cols24 g a b) fun t => rows24 t a b

def permute : Nat → Nat → Nat → Nat
 | 0, g, _ => g
 | n+1, g, code =>
   let a := n%20
   let b := (code &&& 31)%20
   let next := if a == b then g else transpose g a b
   frcN next fun z => permute n z (code >>> 5)

def testCut (g t center fresh move near n code : Nat) :=
  frcN (cutWord g center fresh move near) fun child => Nat.beq (permute n child code) t

def digit (p j : Nat) := (p >>> (5*j)) &&& 31
def prefixBit (p : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => (prefixBit p k) ||| (1 <<< digit p k)
def arcWord (prefixes s r i : Nat) : Nat × Nat :=
  let pre (k : Nat) := CAP.slot 20 prefixes k
  (pre r ^^^ pre (s+1), (pre (r+1) ^^^ pre s) ||| (1 <<< i))
end
end T20.PackedCensus
