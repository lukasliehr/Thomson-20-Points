import T20.CensusProfileDelta
import T20.CensusMaskTree
namespace T20.PackedCensus.Profile
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
open T20.PackedCensus.Restriction (MaskTree)
noncomputable section
def address (x y m : Nat) := (x*20+y)*20+m
def SafeWord (n h d w : Nat) := ∀ x y m : Nat, x<20 → y<20 → m<20 → w.testBit (address x y m)=true →
    Census.histAllowed (n+1) (Abstract.childHist h d x y m)=false

def wordTest (n key w : Nat) := frcN (key/32) fun h => frcN (key%32) fun d =>
  allBelow (fun x => frcN (CAP.slot 400 w x) fun a => Nat.beq a 0 ||
    allBelow (fun y => frcN (CAP.slot 20 a y) fun b => Nat.beq b 0 ||
       allBelow (fun m => !(b.testBit m) || !Census.histAllowed (n+1) (Abstract.childHist h d x y m)) 20) 20) 20

theorem word_at {n key w} (ok : wordTest n key w=true) : SafeWord n (key/32) (key%32) w := by
  intro x y m hx hy hm hbit
  have mark : (CAP.slot 20 (CAP.slot 400 w x) y).testBit m=true := by
    rw [cap_slot_bit hm,cap_slot_bit (by omega : 20*y+m<400),show 400*x+(20*y+m)=address x y m by unfold address;omega]
    exact hbit
  unfold wordTest at ok
  simp only [force_apply] at ok
  obtain zero|a := Bool.or_eq_true_iff.mp ((allBelow_iff _ _).mp ok x hx)
  · rw [Nat.eq_of_beq_eq_true zero] at mark
    simp [CAP.slot] at mark
  obtain zero|b := Bool.or_eq_true_iff.mp ((allBelow_iff _ _).mp a y hy)
  · rw [Nat.eq_of_beq_eq_true zero,Nat.zero_testBit] at mark
    contradiction
  have z := (allBelow_iff _ _).mp b m hm
  simpa only [mark,Bool.not_true,Bool.false_or,Bool.not_eq_true'] using z

def allWords (n : Nat) : MaskTree → Bool
 | .leaf key mask => wordTest n key mask
 | .bin _ a b => allWords n a && allWords n b

theorem empty_word (n h d : Nat) : SafeWord n h d 0 := by
  intro x y m _ _ _ h; simp at h

theorem tree_word (n : Nat) (t : MaskTree) (ok : allWords n t=true) (k : Nat) : SafeWord n (k/32) (k%32) (t.lookup k) := by
  induction t with
  | leaf key w =>
    unfold Restriction.MaskTree.lookup
    split
    · rename_i he
      obtain rfl := Nat.eq_of_beq_eq_true he
      exact word_at ok
    · exact empty_word _ _ _
  | bin p l r il ir =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    unfold Restriction.MaskTree.lookup
    split
    · exact il a
    · exact ir b

end
end T20.PackedCensus.Profile
