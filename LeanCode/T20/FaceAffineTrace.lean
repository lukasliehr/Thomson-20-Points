import T20.FaceAffineScatter
namespace T20.FaceBanks.Scatter
open FaceTile Octants
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem disjoint : ∀ k : Fin 6,(stages k).low &&& (stages k).high=0 := by decide +kernel
private theorem mix_bit (k : Fin 6) (x j : Nat) :
    (mix (stages k) x).testBit j=Octants.read x (input (stages k) j) := by
  have sep := congrArg (fun v => Nat.testBit v j) (disjoint k)
  simp only [Nat.testBit_and,Nat.zero_testBit] at sep
  unfold mix input
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftLeft]
  cases lo : (stages k).low.testBit j <;> cases hi : (stages k).high.testBit j <;>
    by_cases le : (stages k).shift≤j <;> simp_all [Octants.read]
  all_goals simp only [Nat.not_le_of_gt le,decide_false,if_false,Bool.false_and,Octants.read]
def trace : Nat → Nat → Option Nat
  | 0,j => some j
  | k+1,j => (input (stages (Fin.ofNat 6 k)) j).bind (trace k)
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
theorem bits_at (x k j : Nat) : (run x k).testBit j=Octants.read x (trace k j) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [run,frcE,mix_bit,trace]
    cases h : input (stages (Fin.ofNat 6 k)) j with
    | none => rfl
    | some n => exact ih n
def target (q b : Nat) := if b<64 then some (128*q+b) else none
def checks (q : Nat) := CAP.Enum.allBelow (fun b => trace 6 (560*q+b)==target q b) 560
end
end T20.FaceBanks.Scatter
