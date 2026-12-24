import T20.FaceTileRaw
import CAP.Core.Force
namespace T20.FaceTile
noncomputable section
def cloneBits (w x : Nat) := x ||| (x <<< w)
theorem clone_bound (w x : Nat) (hx : x<2^w) : cloneBits w x<2^(w+w) := by
  apply Nat.lt_of_not_ge; intro h
  obtain ⟨i,hi,bit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  have a := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (show w ≤ i by omega)))
  have b := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (show w ≤ i-w by omega)))
  simp only [cloneBits,Nat.testBit_or,Nat.testBit_shiftLeft,a,b,Bool.and_false,Bool.or_self] at bit
  contradiction
theorem clone_bit (w x i : Nat) (hx : x<2^w) (hi : i<2*w) : (cloneBits w x).testBit i = x.testBit (i%w) := by
  by_cases iw : i<w
  · simp [cloneBits,Nat.testBit_shiftLeft,Nat.mod_eq_of_lt iw,not_le.mpr iw]
  · have no := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt iw)))
    have eq : i%w=i-w := by rw [Nat.mod_eq_sub_mod (le_of_not_gt iw),Nat.mod_eq_of_lt (by omega : i-w<w)]
    simp [cloneBits,Nat.testBit_shiftLeft,eq,no,le_of_not_gt iw]
def spreadFour (x : Nat) : Nat := (![0,3,12,15,48,51,60,63,192,195,204,207,240,243,252,255] : Fin 16 → Nat) (Fin.ofNat 16 x)
private theorem closed : ∀ (x : Fin 16), spreadFour x.val<256 ∧ ∀ j : Bin,(spreadFour x.val).testBit j.val = x.val.testBit (j.val/2) := by decide +kernel
private theorem slotBit (v w j b : Nat) (h : b<w) : (CAP.slot w v j).testBit b = v.testBit (w*j+b) := by
  rw [CAP.slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [h,Nat.add_comm]
def octAxis (o : Fin 8) (a : Axis) : Nat := if a=0 then o.val/4 else if a=1 then (o.val/2)%2 else o.val%2
def parentLane (o : Fin 8) (j : Lane) : Lane := Fin.ofNat 512
  (64*(4*octAxis o 0 + (index j 0).val/2) + 8*(4*octAxis o 1 + (index j 1).val/2)+4*octAxis o 2+(index j 2).val/2)
def nibble (parent : Nat) (o : Fin 8) (x y : Nat) := CAP.slot 4 parent (16*(4*octAxis o 0+x)+2*(4*octAxis o 1+y)+octAxis o 2)
def doubleRow (parent : Nat) (o : Fin 8) (x y : Nat) := cloneBits 8 (spreadFour (nibble parent o x y))
def packed4 (w : Nat) (F : Nat → Nat) := F 0 + (F 1 <<< w) + (F 2 <<< (2*w)) + (F 3 <<< (3*w))
theorem packed4_eq (w : Nat) (F : Nat → Nat) : packed4 w F=CAP.packSum w 4 F := by
  simp only [packed4,CAP.packSum,Finset.sum_range_succ,Finset.sum_range_zero,Nat.mul_zero,pow_zero,mul_one,zero_add,Nat.shiftLeft_eq]
  rw [Nat.mul_comm 2 w,Nat.mul_comm 3 w]
def plane (parent : Nat) (o : Fin 8) (x : Nat) := packed4 16 (doubleRow parent o x)
def childMask (parent : Nat) (o : Fin 8) := packed4 128 (fun x => cloneBits 64 (plane parent o x))
private theorem rowBounds (parent : Nat) (o : Fin 8) (x y : Nat) :
    spreadFour (nibble parent o x y)<2^8 ∧ doubleRow parent o x y<2^16 := by
  have h := (closed ⟨nibble parent o x y,CAP.slot_lt ..⟩).1
  exact ⟨h,clone_bound 8 _ h⟩
private theorem planeBounds (parent : Nat) (o : Fin 8) (x : Nat) : plane parent o x<2^64 := by
  rw [plane,packed4_eq]
  exact CAP.packSum_lt 16 4 _ (fun i _ => (rowBounds parent o x i).2)
private theorem layout : ∀ (j : Lane) (o : Fin 8),
    4*(16*(4*octAxis o 0+j.val/128)+2*(4*octAxis o 1+j.val%64/16)+octAxis o 2)+(j.val%8)/2=(parentLane o j).val := by decide +kernel
theorem childMask_bit (parent : Nat) (o : Fin 8) (j : Lane) :
    (childMask parent o).testBit j.val = parent.testBit (parentLane o j).val := by
  let ix := j.val/128
  let iy := j.val%64/16
  have hx : ix<4 := by dsimp [ix]; omega
  have hy : iy<4 := by dsimp [iy]; omega
  have fit (i : Nat) : cloneBits 64 (plane parent o i)<2^128 := clone_bound 64 _ (planeBounds ..)
  have cx := CAP.slot_packSum 128 4 _ (fun i _ => fit i) ix hx
  have rx := congrArg (fun q : Nat => q.testBit (j.val%128)) cx
  rw [slotBit _ _ _ _ (by omega),clone_bit _ _ _ (planeBounds ..) (by omega)] at rx
  have cy := CAP.slot_packSum 16 4 _ (fun i _ => (rowBounds parent o ix i).2) iy hy
  have ry := congrArg (fun q : Nat => q.testBit (j.val%16)) cy
  rw [slotBit _ _ _ _ (by omega),doubleRow,clone_bit _ _ _ (rowBounds ..).1 (by omega)] at ry
  let v : Fin 16 := ⟨nibble parent o ix iy,CAP.slot_lt ..⟩
  let b : Bin := ⟨j.val%8,by omega⟩
  have rz := (closed v).2 b
  change (spreadFour (nibble parent o ix iy)).testBit (j.val%8) = (nibble parent o ix iy).testBit ((j.val%8)/2) at rz
  rw [nibble,slotBit _ _ _ _ (by omega),layout j o] at rz
  rw [childMask,packed4_eq,← show 128*ix+j.val%128=j.val by dsimp [ix];omega,rx]
  rw [show j.val%128%64 = 16*iy+j.val%16 by dsimp [iy];omega,plane,packed4_eq,ry,show j.val%16%8=j.val%8 by omega]
  exact rz
#print axioms childMask_bit
end
end T20.FaceTile
