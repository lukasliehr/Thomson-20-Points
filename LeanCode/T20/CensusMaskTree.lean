import T20.CensusTableSkip
namespace T20.PackedCensus.Restriction
open CAP.Enum
inductive MaskTree
 | leaf (key mask : Nat)
 | bin (pivot : Nat) (left right : MaskTree)
def MaskTree.lookup : MaskTree → Nat → Nat
 | .leaf k m,h => if Nat.beq k h then m else 0
 | .bin p l r,h => if h<p then l.lookup h else r.lookup h
noncomputable def MaskTree.validate (test : Nat → Nat → Bool) : MaskTree → Bool
 | .leaf k m => allBelow (fun d => !(m.testBit d) || test k d) 20
 | .bin _ l r => l.validate test && r.validate test

theorem MaskTree.validated {n : Nat} {test : Nat → Nat → Bool} (sound : ∀ h d, d<20 → test h d=true → ¬Abstract.Possible n h d)
    (t : MaskTree) (ok : t.validate test=true) (h : Nat) : NoCases n h (t.lookup h) := by
  intro d hd m
  induction t with
  | leaf k w =>
    unfold lookup at m
    split at m
    · rename_i eq
      obtain rfl := Nat.eq_of_beq_eq_true eq
      have z := (allBelow_iff _ _).mp ok d hd
      exact sound _ d hd (by simpa only [m,Bool.not_true,Bool.false_or] using z)
    · simp at m
  | bin p l r il ir =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    unfold lookup at m
    split at m
    · exact il a m
    · exact ir b m
end T20.PackedCensus.Restriction
