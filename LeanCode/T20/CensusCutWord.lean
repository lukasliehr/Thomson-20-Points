import T20.CensusBijection
namespace T20.CensusAssociation
open CAP T20.Hull20
noncomputable section

def spread (m : Nat) := (m * CAP.ones 23 20) &&& (ones 24)
def crossWord (m b : Nat) := (m <<< (24*b)) ||| (spread m <<< b)
def eraseWord (g mask : Nat) := g ^^^ (g &&& mask)
def cutWord (g center fresh moved near : Nat) :=
  (eraseWord g (crossWord moved center ||| crossWord 1048575 fresh)) ||| crossWord near fresh

theorem erased_bit (g m k : Nat) : (eraseWord g m).testBit k = (g.testBit k && !m.testBit k) := by
  simp only [eraseWord,Nat.testBit_xor,Nat.testBit_and]
  cases g.testBit k <;> cases m.testBit k <;> rfl

theorem stripe (i j b : Vertex) :
    ((ones 24) <<< b.val).testBit (24*i.val+j.val) = (j==b) := by
  revert i j b
  decide +kernel

theorem cap_slot_bit {w g i j : Nat} (hj : j < w) :
    (CAP.slot w g i).testBit j = g.testBit (w*i+j) := by
  rw [show CAP.slot w g i = ((g >>> (w*i)) &&& (2^w-1)) by unfold CAP.slot; rw [CAP.mask_eq]; rfl]
  simp [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,hj,Nat.add_comm]

theorem spread_bit (m : Nat) (hm : m < 2^20) (r : Vertex) :
    (spread m).testBit (24*r.val) = m.testBit r.val := by
  have h : m * CAP.ones 23 20 = CAP.packSum 23 20 (fun _ => m) := by
    rw [CAP.packSum_const,CAP.ones_eq 23 20 (by decide)]
  rw [spread,Nat.testBit_and,unit24,Bool.and_true,h,show 24*r.val=23*r.val+r.val by omega,
    ← cap_slot_bit (by have := r.isLt; omega),
    CAP.slot_packSum _ _ _ (fun _ _ => hm.trans_le (by decide)) _ r.isLt]

theorem col_placed (m : Nat) (hm : m < 2^20) (b r c : Vertex) :
    ((spread m) <<< b.val).testBit (24*r.val+c.val) = ((c==b) && m.testBit r.val) := by
  by_cases e : c=b
  · subst c
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
      show 24*r.val+b.val-b.val=24*r.val by omega,spread_bit m hm,beq_self_eq_true,Bool.true_and]
  · have h := stripe r c b
    rw [show (c==b)=false by simp [e]] at h ⊢
    simp only [spread,Nat.shiftLeft_and_distrib,Nat.testBit_and,h,Bool.and_false,Bool.false_and]

theorem row_placed (m : Nat) (hm : m < 2^20) (b r c : Vertex) :
    (m <<< (24*b.val)).testBit (24*r.val+c.val) = ((r==b) && m.testBit c.val) := by
  rcases lt_trichotomy r.val b.val with lo|eq|hi
  · have h := c.isLt
    simp [Nat.testBit_shiftLeft,show ¬24*b.val≤24*r.val+c.val by omega,show r≠b from fun e => lo.ne (congrArg Fin.val e)]
  · obtain rfl : r=b := Fin.ext eq
    simp [Nat.testBit_shiftLeft]
  · have h : 20 ≤ 24*r.val+c.val-24*b.val := by omega
    have le : m < 2^(24*r.val+c.val-24*b.val) := hm.trans_le (Nat.pow_le_pow_right (by decide) h)
    simp [Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow le,show r≠b from fun e => hi.ne' (congrArg Fin.val e)]

theorem crossWord_bit {m : Nat} (hm : m < 2^20) (b r c : Vertex) :
    (crossWord m b.val).testBit (24*r.val+c.val) =
    (((r==b) && m.testBit c.val) || ((c==b) && m.testBit r.val)) := by
  rw [crossWord,Nat.testBit_or,row_placed m hm,col_placed m hm]

end
end T20.CensusAssociation
