import T20.CensusThinReceipt
namespace T20.PackedCensus.Fused
open CAP CAP.Enum
noncomputable section
def append (width acc v : Nat) := Nat.add (Nat.shiftLeft acc width) v
def collect (permute : Nat → Nat → Nat → Nat) (width : Nat) (dst : Nat → Nat) (g n jobs base len : Nat) :
    Nat → Nat → Nat → Nat → Bool
 | 0, a, b, c => frcN a fun x => frcN b fun y => frcN c fun z => Nat.beq (permute len x z) y
 | k+1,a,b,c => frcN (Thin.job jobs (base+k)) fun w =>
    collect permute width dst g n jobs base len k
      (append width a (CAP.slot width (Thin.parentCut g n w) 0))
      (append width b (CAP.slot width (dst (Thin.idx w)) 0))
      (append width c (Nat.shiftRight w 65))
def group (permute : Nat → Nat → Nat → Nat) (width : Nat) (dst : Nat → Nat) (g n jobs base len : Nat) :=
  collect permute width dst g n jobs base len len 0 0 0
def allSlices (batch : Nat) (f : Nat → Nat → Bool) (total : Nat) :=
  allBelow (fun k => frcN (Nat.mul k batch) fun lo => f lo (min batch (total-lo))) ((total+(batch-1))/batch)
end
end T20.PackedCensus.Fused
