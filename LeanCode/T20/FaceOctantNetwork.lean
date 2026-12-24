import T20.FaceOctantNetworkData
namespace T20.FaceTile.Octants
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def mix (g : Step) (x : Nat) := (x &&& g.low) ||| ((x <<< g.shift) &&& g.high)
def input (g : Step) (j : Nat) : Option Nat :=
  if g.low.testBit j then some j else if g.high.testBit j && g.shift≤j then some (j-g.shift) else none
def read (x : Nat) : Option Nat → Bool
  | none => false
  | some j => x.testBit j
private theorem separate : ∀ k : Fin 11,(stage k).low &&& (stage k).high=0 := by decide +kernel
theorem mix_bit (k : Fin 11) (x j : Nat) :
    (mix (stage k) x).testBit j=read x (input (stage k) j) := by
  have sep := congrArg (fun v => Nat.testBit v j) (separate k)
  simp only [Nat.testBit_and,Nat.zero_testBit] at sep
  unfold mix input
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftLeft]
  cases lo : (stage k).low.testBit j <;> cases hi : (stage k).high.testBit j <;>
    by_cases le : (stage k).shift≤j <;> simp_all [read]
  all_goals simp only [Nat.not_le_of_gt le,decide_false,if_false,Bool.false_and,read]
def run (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => CAP.frcN (run x k) (mix (stage (Fin.ofNat 11 k)))
def back : Nat → Nat → Option Nat
  | 0,j => some j
  | k+1,j => (input (stage (Fin.ofNat 11 k)) j).bind (back k)
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
theorem bits (x k j : Nat) : (run x k).testBit j=read x (back k j) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [run,frcE,mix_bit,back]
    cases h : input (stage (Fin.ofNat 11 k)) j with
    | none => rfl
    | some q => exact ih q
private theorem targets : ∀ j : Lane,back 11 j.val=some (parentLane 0 j).val := by decide +kernel
private theorem origins : ∀ (o : Fin 8) (j : Lane),offset o+(parentLane 0 j).val=(parentLane o j).val := by decide +kernel
def child (x : Nat) (o : Fin 8) := (run (x >>> offset o) 11) &&& ((1 <<< 512)-1)
theorem child_eq (x : Nat) (o : Fin 8) : child x o=childMask x o := by
  apply Nat.eq_of_testBit_eq;intro k
  rw [child,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases hk : k<512
  · let j : Lane := ⟨k,hk⟩
    simp only [decide_eq_true hk,Bool.and_true]
    change (run (x >>> offset o) 11).testBit j.val=(childMask x o).testBit j.val
    rw [bits,targets,childMask_bit,read,Nat.testBit_shiftRight,origins]
  · rw [decide_eq_false hk,Bool.and_false]
    exact (Nat.testBit_lt_two_pow ((FacePlan.child_bounded x o).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hk)))).symm
#print axioms child_eq
end
end T20.FaceTile.Octants
