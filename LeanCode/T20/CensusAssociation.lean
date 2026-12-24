import CAP.Core.Force
import CAP.Enum.ListSound
import Mathlib.Data.Nat.Factorial.Basic
namespace T20.CensusAssociation
open CAP CAP.Enum
noncomputable section
def takeLE (b o n : Nat) := (b >>> (8*o)) &&& ((1 <<< (8*n))-1)
def digit (p i : Nat) := (p >>> (5*i)) &&& 31
def decreasing : Nat → List Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,avail,r =>
    let fac := n.factorial
    let d := r / fac
    let v := (avail[d]?).getD 20
    v ||| ((decreasing n (avail.eraseIdx d) (r%fac)) <<< 5)
def reversePowers (p : Nat) := Nat.rec (motive:=fun _ => Nat) 0 (fun j v => v ||| (1 <<< (32*(19-j)+digit p j))) 20
def ones (w : Nat) := ((1 <<< (20*w))-1) / ((1 <<< w)-1)
def identityPowers (w : Nat) := Nat.rec (motive:=fun _ => Nat) 0 (fun j v => v ||| (1 <<< (w*(19-j)+j))) 20
def column (g j width laneUnit multiplier : Nat) := ((((g >>> j) &&& laneUnit) * multiplier) >>> (19*width)) &&& 1048575
def forms (g width : Nat) := Nat.beq (g &&& ((ones width)*1048575)) g
def matched (src dst rank : Nat) : Bool :=
    Nat.blt rank 2432902008176640000 && forms src 32 && forms dst 24 &&
    frcN (decreasing 20 (List.range 20) rank) fun p =>
    frcN (reversePowers p) fun k =>
    frcN (ones 32) fun a => frcN (ones 24) fun b => frcN (identityPowers 24) fun id =>
    allBelow (fun j => Nat.beq (column src j 32 a k) (column dst (digit p j) 24 b id)) 20
def rowOK (masks joins : Nat) (targetRow : Nat → Nat) (j : Nat) :=
   frcN (takeLE joins (11*j) 3) fun q => Nat.blt q 33493 &&
   frcN (takeLE masks (80*j) 80) fun g => frcN (targetRow q) fun t =>
   matched g t (takeLE joins (11*j+3) 8)
def blockOK (masks joins : Nat) (targetRow : Nat → Nat) (start count : Nat) :=
    allBelow (fun j => rowOK masks joins targetRow (start+j)) count
end
end T20.CensusAssociation
