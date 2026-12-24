import T20.CensusStream
namespace T20.PackedCensus
open CAP T20.Hull20
noncomputable section

def pop8 (j : Nat) := CAP.slot 4 95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224 j
def pop4 (j : Nat) := CAP.slot 4 4841987667533046032 j
theorem pop8_table (j : Fin 256) : pop8 j.val = bitsBelow j.val 8 := by revert j; decide +kernel
theorem pop4_table (j : Fin 16) : pop4 j.val = bitsBelow j.val 4 := by revert j; decide +kernel

theorem bits_split (m s t : Nat) : bitsBelow m (s+t) = bitsBelow m s + bitsBelow (m >>> s) t := by
  induction t with
  | zero => simp [bitsBelow]
  | succ t ih => rw [Nat.add_succ,bitsBelow,ih,bitsBelow,Nat.testBit_shiftRight,Nat.add_assoc]

theorem bits_mask (m s n : Nat) (h : n ≤ s) :
    bitsBelow (m &&& (2^s-1)) n = bitsBelow m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bitsBelow,bitsBelow,ih (by omega),Nat.testBit_and,Nat.testBit_two_pow_sub_one,
      decide_eq_true (by omega : n<s),Bool.and_true]

def fastPop (m : Nat) :=
  pop8 (m &&& 255) + pop8 ((m >>> 8) &&& 255) + pop4 ((m >>> 16) &&& 15)

theorem fastPop_eq (m : Nat) : fastPop m = pop m := by
  have e8 (w : Nat) : pop8 (w &&& 255) = bitsBelow w 8 := by
    rw [pop8_table (⟨w &&& 255,Nat.and_le_right.trans_lt (by decide)⟩ : Fin 256)]
    exact bits_mask w 8 8 (by decide)
  have e4 (w : Nat) : pop4 (w &&& 15) = bitsBelow w 4 := by
    rw [pop4_table (⟨w &&& 15,Nat.and_le_right.trans_lt (by decide)⟩ : Fin 16)]
    exact bits_mask w 4 4 (by decide)
  rw [fastPop,e8,e8,e4,pop,show 20=16+4 by decide,bits_split,
    show 16=8+8 by decide,bits_split m 8 8]

def fastRows (g : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => fastRows g i + frcN (CAP.slot 24 g i) fun m => unitOrZero (fastPop m)
theorem fastRows_eq (g n : Nat) : fastRows g n = sumRows g n := by
  induction n with
  | zero => rfl
  | succ n ih => change fastRows g n + unitOrZero (fastPop _) = sumRows g n + unitOrZero (pop _); rw [ih,fastPop_eq]

end
end T20.PackedCensus
