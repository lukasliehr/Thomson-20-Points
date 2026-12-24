import T20.RankAccess.Unions
import T20.RankAccess.Raw
import T20.Rank.PriceRegistry
namespace T20.Rank.Access
noncomputable section
def edgeNo (g f a : Nat) := u8 axesTable (216*g+3*f+a)
def vertexNo (g f a : Nat) := u8 axesTable (216*g+108+3*f+a)
def angleCoeff (m g f a : Nat) := FacePilot.signed m 32 (500+vertexNo g f a)
def dihedralCoeff (m g f k : Nat) := FacePilot.signed m 32 (736+4*edgeNo g f (k/4)+k%4)
def signCheck (m g f sig : Nat) :=
  CAP.Enum.allBelow (fun a => let v := angleCoeff m g f a
    sig.testBit a == decide (0<v) && sig.testBit (a+3) == decide (v<0)) 3 &&
  CAP.Enum.allBelow (fun k => let v := dihedralCoeff m g f k
    0≤v && v≤2^26 && sig.testBit (k+6) == decide (v≠0)) 12
def firstRow (raw f : Nat) := u16 raw f
def lastRow (raw f : Nat) := u16 raw (f+1)
def faceGroup (raw f : Nat) := u8 raw (74+f)
def rowNumber (raw j : Nat) := u16 raw (55+5*j)
def rowBits (raw j : Nat) := ((raw >>> (8*(112+10*j))) &&& (2^64-1))
def highAt (raw f x y z : Nat) : Prop := ∃ j, firstRow raw f ≤ j ∧ j < lastRow raw f ∧
    rowNumber raw j=64*x+y ∧ (rowBits raw j).testBit z = true

def faceValid (m g maxLevel raw f : Nat) := CAP.frcN (firstRow raw f) fun start => CAP.frcN (lastRow raw f) fun stop =>
  start≤stop && if start=stop then true else
    let s := faceGroup raw f
    maxLevel==128 && s<40 && signCheck m g f (signature s) &&
      CAP.frcN (unionBank (Fin.ofNat 40 s)) fun dict => CAP.Enum.allBelow (fun a =>
       CAP.frcN (rowNumber raw (start+a)) fun j => j < 4096 &&
         contains (u64 dict j) (rowBits raw (start+a))) (stop-start)
def testFaces (r : Fin 1169) (raw size : Nat) := CAP.frcN (matrixFor r) fun m =>
  CAP.frcN (Rank.graphId (Rank.fileFor r)).val fun g => CAP.frcN (Rank.entryLevel r) fun lev =>
  CAP.frcN raw fun v => firstRow v 0==0 && 110+10*(lastRow v 35)==size &&
    CAP.Enum.allBelow (faceValid m g lev v) 36
end
end T20.Rank.Access
