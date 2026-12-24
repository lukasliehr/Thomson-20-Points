import T20.RankAccess.Kernel
import T20.DihedralRoots
namespace T20.Rank.Access
noncomputable section
def u64 (n j : Nat) := (n >>> (64*j)) &&& (2^64-1)
def signatureWords : Nat := fileSlice% "work/rank/coverage/catalogue-signatures.bin" 0 160
def signature (s : Nat) := u32 signatureWords s
def sigPart (s : Nat) := s &&& 63
def dihPart (s : Nat) := s >>> 6
def permitted (w s : Nat) := allowed w && contains (ang w) (sigPart s) && contains (dih w) (dihPart s)
def checkUnion (parents union sig : Nat) := CAP.frcN sig fun s => CAP.Enum.allBelow (fun y =>
  CAP.frcN (u64 union y) fun b => if b=0 then true else CAP.Enum.allBelow (fun z =>
    if b.testBit z then CAP.frcN (u32 parents (64*y+z)) fun p => permitted p s else true) 64) 64
end
end T20.Rank.Access
