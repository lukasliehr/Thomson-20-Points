import T20.GridFineCells
import CAP.Enum.ListSound
import CAP.Core.Force
namespace T20.RankVisit
noncomputable section
def lowMask := ((2:ℕ)^(8*128)-1)/255
theorem lane_one : ∀ i : Fin 128,lowMask.testBit (8*i.val)=true := by decide +kernel
def source (flags j b : ℕ) := (flags >>> (8*(j*128)+b)) &&& lowMask
def slice (n0 n1 j : ℕ) (p : Fin 8) (a : ℕ) :=
  let n := if p.val.testBit 0 then n1 else n0
  n >>> (8*((j+(p.val.testBit 1).toNat)*129+(p.val.testBit 2).toNat)+a)
def covers (m val : ℕ) := decide ((m &&& val)=m)
def row (flags j raw n0 n1 a0 a1 : ℕ) : Bool :=
  let used := source flags j 0; let active := source flags j 1
  (decide (∀ p : Fin 8,covers used (slice n0 n1 j p 0)=true ∧
    ∀ a : Fin 3, covers active (slice a0 a1 j p a.val)=true)) &&
    CAP.Enum.allBelow (fun k => !flags.testBit (8*(j*128+k)) || flags.testBit (8*(j*128+k)+1) ||
      decide (FineCells.field 32 j k 0 raw<0)) 128

private theorem source_at (flags j b : ℕ) (k : Fin 128) :
    (source flags j b).testBit (8*k.val)=flags.testBit (8*(j*128+k.val)+b) := by
  simp only [source,Nat.testBit_and,lane_one,Bool.and_true,Nat.testBit_shiftRight]
  congr 1; omega

private theorem covers_at {m val bit : ℕ} (h : covers m val=true) (v : m.testBit bit=true) : val.testBit bit=true := by
  have e := congrArg (fun n : ℕ => n.testBit bit) (of_decide_eq_true h)
  simpa only [Nat.testBit_and,v,Bool.true_and] using e

def cornerBit (n0 n1 j k : ℕ) (p : Fin 8) (a : ℕ) :=
  let n := if p.val.testBit 0 then n1 else n0
  n.testBit (8*((j+(p.val.testBit 1).toNat)*129+(k+(p.val.testBit 2).toNat))+a)

private theorem reads (x y j k : ℕ) (p : Fin 8) (a : ℕ) :
    (slice x y j p a).testBit (8*k) = cornerBit x y j k p a := by
  unfold slice cornerBit; rw [Nat.testBit_shiftRight]; congr 1; omega

theorem row_sound {flags j raw n0 n1 a0 a1 : ℕ} (h : row flags j raw n0 n1 a0 a1=true) (k : Fin 128)
    (req : flags.testBit (8*(j*128+k.val))=true) :
    (∀ p : Fin 8,cornerBit n0 n1 j k.val p 0=true) ∧
    (0 ≤ FineCells.field 32 j k.val 0 raw → ∀ p : Fin 8, ∀ a : Fin 3,cornerBit a0 a1 j k.val p a.val=true) := by
  obtain ⟨c,e⟩ := Bool.and_eq_true_iff.mp h
  have table := of_decide_eq_true c
  have used : (source flags j 0).testBit (8*k.val)=true := by simpa only [source_at,Nat.add_zero] using req
  refine ⟨fun p => (reads ..) ▸ covers_at (table p).1 used,?_⟩
  intro positive p a
  have b := (CAP.Enum.allBelow_iff _ _).mp e k.val k.isLt
  simp only [req,Bool.not_true,Bool.false_or,not_lt.mpr positive,decide_false,Bool.or_false] at b
  have act : (source flags j 1).testBit (8*k.val)=true := (source_at ..).trans b
  exact (reads ..) ▸ covers_at ((table p).2 a) act
#print axioms row_sound
end
end T20.RankVisit
