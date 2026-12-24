import T20.CensusTargetBank
import T20.GlobalContract
import CAP.Core.PackedLemmas

namespace T20.CensusAssociation
open CAP CAP.Enum T20.Hull20
noncomputable section

def laneGraph (w g : Nat) : AdjTable := fun i j => g.testBit (w*i.val+j.val)

def col24 (g j : Nat) := (g >>> j) &&& (ones 24)

def pointOK (src dst aligned p inv j : Nat) : Bool :=
  frcN (digit p j) fun k =>
    Nat.blt k 20 && Nat.beq (digit inv k) j &&
    Nat.beq (CAP.slot 24 aligned j &&& 1048575) (CAP.slot 32 dst k &&& 1048575) &&
    Nat.beq (col24 src j) (col24 aligned k)

def graphOK (src dst aligned p inv : Nat) := allBelow (pointOK src dst aligned p inv) 20

theorem unit24 (i : Vertex) : (ones 24).testBit (24*i.val) = true := by
  revert i
  decide +kernel

theorem col24_bit (g j : Nat) (i : Vertex) :
    (col24 g j).testBit (24*i.val) = g.testBit (24*i.val+j) := by
  simp [col24,Nat.testBit_and,unit24,Nat.testBit_shiftRight,Nat.add_comm]

theorem slot20_bit {w : Nat} (hw : 20 ≤ w) (g i : Nat) (j : Vertex) :
   ((CAP.slot w g i) &&& 1048575).testBit j.val = g.testBit (w*i+j.val) := by
  rw [show CAP.slot w g i = ((g >>> (w*i)) &&& (2^w-1)) by unfold CAP.slot; rw [CAP.mask_eq]; rfl,show 1048575 = (2:Nat)^20-1 by decide]
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
    decide_eq_true j.isLt,decide_eq_true (j.isLt.trans_le hw),Bool.and_true,Nat.add_comm]

theorem graphOK_sound {src dst aligned p inv : Nat} (h : graphOK src dst aligned p inv = true) :
    Same (laneGraph 24 src) (laneGraph 32 dst) := by
  have ht (j : Vertex) := (allBelow_iff _ _).mp h j.val j.isLt
  have e (j : Vertex) : digit p j.val < 20 ∧ digit inv (digit p j.val) = j.val ∧
      (CAP.slot 24 aligned j.val &&& 1048575) = (CAP.slot 32 dst (digit p j.val) &&& 1048575) ∧
      col24 src j.val = col24 aligned (digit p j.val) := by
    simpa only [pointOK,CAP.frcN,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,and_assoc] using ht j
  let f (j : Vertex) : Vertex := ⟨digit p j.val,(e j).1⟩
  have hi : Function.Injective f := fun i j he => Fin.ext
    ((e i).2.1.symm.trans ((congrArg (fun (k : Vertex) => digit inv k.val) he).trans (e j).2.1))
  refine ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hi),fun i j => ?_⟩
  have hc := congrArg (fun v : Nat => v.testBit (24*i.val)) (e j).2.2.2
  have hr := congrArg (fun v : Nat => v.testBit (f j).val) (e i).2.2.1
  simp only [col24_bit] at hc
  rw [slot20_bit (by decide),slot20_bit (by decide)] at hr
  exact hc.trans hr

end
end T20.CensusAssociation
