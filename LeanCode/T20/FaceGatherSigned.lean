import T20.FaceGather
namespace T20.FaceTile.Gather
open Finset
noncomputable section
set_option maxRecDepth 20000
def asWord (f : Bin → ℤ) := ∑ z,f z*(2:ℤ)^(96*z.val)
def signMask : Nat := 2^31*CAP.ones 96 8
def signedWord (s v k : Nat) : ℤ :=
  CAP.frcN (gather8 s (v >>> (32*k)) % 2^(96*8)) fun w => (w:ℤ)-2*((w &&& signMask:Nat):ℤ)
private theorem frcE {α} (z : Nat) (f : Nat → α) : CAP.frcN z f=f z := rfl
private theorem signSlot (j : Bin) : CAP.slot 96 signMask j.val=2^31 := by
  rw [signMask,CAP.ones_eq 96 8 (by decide),←CAP.packSum_const]
  exact CAP.slot_packSum _ _ _ (fun _ _ => by decide) _ j.isLt
private theorem as_slots (x : Nat) (hx : x<2^(96*8)) : (x:ℤ) = asWord (fun j => (CAP.slot 96 x j.val:ℤ)) := by
  rw [asWord,Fin.sum_univ_eq_sum_range (fun i => (CAP.slot 96 x i:ℤ)*2^(96*i)) 8]
  simpa only [CAP.packSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun v : Nat => (v:ℤ)) (CAP.packSum_slot 96 8 x hx).symm
private theorem combine_sign (x : Nat) (h : x<2^32) :
    (x:ℤ)-2*((x &&& 2^31:Nat):ℤ) = (if x<2^31 then (x:ℤ) else (x:ℤ)-2^32) := by
  have hi := CAP.and_hi 32 31 x (by decide) h
  change x &&& 2^31 = _ at hi
  rw [hi]
  split <;> push_cast <;> omega
private theorem fieldDigit (r v k : Nat) (hs : r=16 ∨ r=19) (j : Bin) :
    digit (32*r) (v >>> (32*k)) j.val=FacePilot.slot v 32 (j.val*r+k) := by
  unfold digit loMask FacePilot.slot
  rw [CAP.slot_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : 32≤32*r)),
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,Nat.shiftRight_eq_div_pow]
  congr 3;ring
theorem signedWord_eq (r v k : Nat) (hs : r=16 ∨ r=19) :
    signedWord (32*r) v k=asWord (fun j => FacePilot.signed v 32 (j.val*r+k)) := by
  let w := gather8 (32*r) (v >>> (32*k)) % 2^(96*8)
  have ss : 32*r=512 ∨ 32*r=608 := by omega
  have hb : w<2^(96*8) := Nat.mod_lt _ (by positivity)
  have atW (j : Bin) : CAP.slot 96 w j.val=FacePilot.slot v 32 (j.val*r+k) := (CAP.slot_mod 96 _ 8 j j.isLt).trans ((read _ _ ss _).trans (fieldDigit r v k hs j))
  have atM (j : Bin) : CAP.slot 96 (w &&& signMask) j.val = (CAP.slot 96 w j.val &&& 2^31) := by
    rw [CAP.slot_eq,Nat.and_div_two_pow,Nat.and_mod_two_pow,←CAP.slot_eq,←CAP.slot_eq,signSlot]
  rw [signedWord,frcE]
  change (w:ℤ)-2*((w &&& signMask:Nat):ℤ)=_
  rw [as_slots w hb,as_slots _ (Nat.and_le_left.trans_lt hb)]
  unfold asWord;rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro j _
  dsimp only
  rw [atM,atW]
  let x := FacePilot.slot v 32 (j.val*r+k)
  have hx := combine_sign x (Nat.mod_lt _ (by decide))
  change (x:ℤ)*(2:ℤ)^(96*j.val) - 2*(((x &&& 2^31:Nat):ℤ)*(2:ℤ)^(96*j.val)) = (if x<2^31 then (x:ℤ) else (x:ℤ)-2^32)*(2:ℤ)^(96*j.val)
  rw [←hx]; ring
end
end T20.FaceTile.Gather
