import T20.RankGrid.CubeBank
import CAP.Enum.Kernel
import CAP.Core.Force
import CAP.Core.Packed
namespace T20.RankAngles.Kernel
open CAP
noncomputable section
def shortWord (raw j k : Nat) := raw >>> (608*(128*j+k)) &&& (2^224-1)
def recipWord (raw j k : Nat) := raw >>> (64*(j*128+k)) &&& (2^64-1)
def part (x a : Nat) := x >>> (32*a) &&& (2^32-1)
def fields (x y a b c : Nat) : Bool :=
  Nat.beq (part x 0) (part y 0) &&
  Nat.beq (part x (1+a)) (part y 1) && Nat.beq (part x (4+a)) (part y 4) &&
  Nat.beq (part x (1+b)) (part y 2) && Nat.beq (part x (4+b)) (part y 5) &&
  Nat.beq (part x (1+c)) (part y 3) && Nat.beq (part x (4+c)) (part y 6)

def link (i j k a b c d e : Nat) : Bool :=
  let use := maskO i j k
  (use == maskO j k i) && (use == maskO i k j) &&
    if use then
      frcN (shortWord a j k) fun s =>
      frcN (recipWord c j k) fun t =>
      Nat.beq t (recipWord d k i) && Nat.beq t (recipWord c k j) &&
      (frcN (shortWord b k i) fun r => fields s r 1 2 0) &&
      (frcN (shortWord a k j) fun r => fields s r 0 2 1)
    else !e.testBit (8*(128*j+k)) || Nat.ble (2^31) (part (shortWord a j k) 0)

def row (i j : Nat) : Bool :=
  frcN (rawCubeBanks[i]!) fun a => frcN (rawCubeBanks[j]!) fun b =>
  frcN (invCubeBanks[i]!) fun c => frcN (invCubeBanks[j]!) fun d =>
  frcN (visitBanks[i]!) fun e => Enum.allBelow (fun k => link i j k a b c d e) 128
end
end T20.RankAngles.Kernel
