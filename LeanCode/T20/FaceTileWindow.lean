import T20.FaceTileRaw
namespace T20.FaceTile
noncomputable section
def window (v w start len : Nat) := (v >>> (w*start)) % 2^(w*len)
private theorem slot_bit (v w j b : Nat) (h : b<w) : (CAP.slot w v j).testBit b = v.testBit (w*j+b) := by
  rw [CAP.slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [h,Nat.add_comm]

theorem window_slot (v w start len i : Nat) (h : i<len) : CAP.slot w (window v w start len) i = CAP.slot w v (start+i) := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b<w
  · have bound : w*i+b<w*len := (Nat.add_lt_add_left hb (w*i)).trans_le (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left w h)
    rw [slot_bit _ _ _ _ hb,slot_bit _ _ _ _ hb,window,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show decide (w*i+b<w*len)=true from decide_eq_true bound,Bool.true_and]
    congr 1; ring
  · have less : ∀ x j, CAP.slot w x j < 2^b := fun x j => (CAP.slot_lt w x j).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hb))
    rw [Nat.testBit_lt_two_pow (less ..),Nat.testBit_lt_two_pow (less ..)]

private theorem slot_eq (v w j : Nat) : FacePilot.slot v w j = CAP.slot w v j := by
  change (v >>> (j*w)) % 2^w = (v >>> (w*j)) &&& ((1 <<< w)-1)
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.mul_comm j w]
theorem window_signed (v start len i : Nat) (h : i<len) :
    FacePilot.signed (window v 32 start len) 32 i = FacePilot.signed v 32 (start+i) := by
  simp only [FacePilot.signed,slot_eq,window_slot _ _ _ _ _ h]
def lane (r : Fin 64) (z : Bin) : Lane := ⟨8*r.val+z.val,by omega⟩
private theorem idx (r : Fin 64) (z : Bin) : (index (lane r z) 0).val=r.val/8 ∧
    (index (lane r z) 1).val=r.val%8 ∧ (index (lane r z) 2).val=z.val := by
  revert r z; decide +kernel

def nodeRow (l : Layer) (t : Position) (c : Corner) (r : Fin 64) : Nat :=
  let nx := 8*t.x+r.val/8+(c.val.testBit 0).toNat
  let ny := 8*t.y+r.val%8+(c.val.testBit 1).toNat
  let nz := 8*t.z+(c.val.testBit 2).toNat
  window (l.node nx) 32 ((ny*(l.bins+1)+nz)*16) 128
def errRow (l : Layer) (t : Position) (r : Fin 64) :=
  window (l.error (8*t.x+r.val/8)) 32 (((8*t.y+r.val%8)*l.bins+8*t.z)*19) 152
theorem node_row_eq (l : Layer) (t : Position) (c : Corner) (r : Fin 64) (z : Bin) (k : Fin 16) :
    FacePilot.signed (nodeRow l t c r) 32 (16*z.val+k.val) = readN l t (lane r z) c k.val := by
  rw [nodeRow,window_signed _ _ _ _ (by omega)]
  unfold readN nodeIndex cubeIndex
  simp only [(idx r z).1,(idx r z).2.1,(idx r z).2.2,
    if_pos (show (0:Axis)=0 from rfl),if_neg (by decide : (1:Axis)≠0),if_pos (show (1:Axis)=1 from rfl),
    if_neg (by decide : (2:Axis)≠0),if_neg (by decide : (2:Axis)≠1),↓reduceIte,show (0:Axis).val=0 from rfl,show (1:Axis).val=1 from rfl,show (2:Axis).val=2 from rfl]
  congr 1 <;> first | apply congrArg l.node; ring | ring
theorem err_row_eq (l : Layer) (t : Position) (r : Fin 64) (z : Bin) (k : Fin 19) :
    FacePilot.signed (errRow l t r) 32 (19*z.val+k.val) = readE l t (lane r z) k.val := by
  rw [errRow,window_signed _ _ _ _ (by omega)]
  unfold readE cubeIndex
  simp only [(idx r z).1,(idx r z).2.1,(idx r z).2.2,
    if_pos (show (0:Axis)=0 from rfl),if_neg (by decide : (1:Axis)≠0),if_pos (show (1:Axis)=1 from rfl),
    if_neg (by decide : (2:Axis)≠0),if_neg (by decide : (2:Axis)≠1),↓reduceIte,show (0:Axis).val=0 from rfl,show (1:Axis).val=1 from rfl,show (2:Axis).val=2 from rfl]
  congr 1 <;> first | apply congrArg l.error; ring | ring
end
end T20.FaceTile
