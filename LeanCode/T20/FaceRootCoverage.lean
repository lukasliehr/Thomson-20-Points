import T20.FaceRoot
import T20.FaceRatePath
namespace T20.FaceRoot
open FaceTile Routing
noncomputable section
def scatteredByte (x : Nat) := CAP.packSum 8 8 (fun j => (x.testBit j).toNat)
def scattered (x : Nat) := CAP.packSum 64 64 (fun j => scatteredByte (bytes x j 1))
private theorem slotBit (v w j b : Nat) (h : b<w) : (CAP.slot w v j).testBit b = v.testBit (w*j+b) := by
  rw [CAP.slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [h,Nat.add_comm]
private theorem units8 (n : Nat) : FaceRate.units 8 n = CAP.packSum 8 n (fun _ => 1) := CAP.ones_eq 8 n (by decide)
private theorem byteBit (x : Nat) (j : Fin 8) : (scatteredByte x).testBit (8*j.val) = x.testBit j.val := by
  have got := CAP.slot_packSum 8 8 (fun i => (x.testBit i).toNat) (fun i _ => by cases x.testBit i <;> decide) j.val j.isLt
  have b := congrArg (fun u : Nat => u.testBit 0) got
  rw [slotBit _ _ _ _ (by decide),Nat.add_zero] at b
  cases h : x.testBit j.val <;> simpa [scatteredByte,h] using b
theorem scatter_bit (x : Nat) (j : Lane) : (scattered x).testBit (8*j.val)=x.testBit j.val := by
  let byte := j.val/8
  let bit : Fin 8 := ⟨j.val%8,by omega⟩
  have b64 (u : Nat) : scatteredByte u < 2^64 := CAP.packSum_lt 8 8 _ (fun i _ => by cases u.testBit i <;> decide)
  have eq := CAP.slot_packSum 64 64 (fun q => scatteredByte (bytes x q 1)) (fun q _ => b64 _) byte (by dsimp [byte]; omega)
  have e := congrArg (fun z : Nat => z.testBit (8*bit.val)) eq
  rw [slotBit _ _ _ _ (by omega),byteBit] at e
  change _ = (CAP.slot 8 x byte).testBit bit.val at e
  rw [slotBit _ _ _ _ bit.isLt] at e
  have lo : 8*byte+bit.val=j.val := by dsimp [byte,bit]; omega
  have hi : 64*byte+8*bit.val=8*j.val := by omega
  rw [lo,hi] at e
  exact e

def needMask (r : Nat) :=
  let units := FaceRate.units 8 512
  FaceRate.folds (FaceRate.layerWord r 0 &&& (254*units)) &&& units
private theorem andSlot (w x y j : Nat) : CAP.slot w (x &&& y) j = CAP.slot w x j &&& CAP.slot w y j := by
  rw [CAP.slot_eq,CAP.slot_eq,CAP.slot_eq,Nat.and_div_two_pow,Nat.and_mod_two_pow]
theorem needed (r : Nat) (j : Lane) : (needMask r).testBit (8*j.val) = decide (2 ≤ FaceRate.label r 0 j.val) := by
  let x := FaceRate.layerWord r 0
  let a := FaceRate.units 8 512
  have u : CAP.slot 8 a j.val=1 := by rw [show a=CAP.packSum 8 512 (fun _ => 1) from units8 _]; exact CAP.slot_packSum _ _ _ (fun _ _ => by decide) _ j.isLt
  have am : CAP.slot 8 (254*a) j.val=254 := by
    rw [show a=CAP.packSum 8 512 (fun _ => 1) from units8 _,← CAP.packSum_const]
    exact CAP.slot_packSum _ _ _ (fun _ _ => by decide) _ j.isLt
  have au := congrArg (fun v : Nat => v.testBit 0) u
  rw [slotBit _ _ _ _ (by decide),Nat.add_zero] at au
  have eqByte : ∀ t : Fin 256, decide ((t.val &&& 254) != 0) = decide (2≤t.val) := by decide +kernel
  let v := x &&& (254*a)
  have f0 : (FaceRate.folds v).testBit (8*j.val) = decide (CAP.slot 8 v j.val≠0) := by
    have sh := congrArg (fun z : Nat => z.testBit 0) (FaceRate.foldShift v (8*j.val))
    rw [Nat.testBit_shiftRight,Nat.add_zero,FaceRate.flag] at sh
    simpa only [CAP.slot_eq,Nat.shiftRight_eq_div_pow,show (2:Nat)^8=256 by decide] using sh
  change (FaceRate.folds v &&& a).testBit (8*j.val) = decide (2≤CAP.slot 8 x j.val)
  rw [Nat.testBit_and,au,Nat.testBit_one_zero,Bool.and_true,f0,show CAP.slot 8 v j.val = (CAP.slot 8 x j.val) &&& 254 by dsimp only [v]; rw [andSlot,am]]
  have eq := eqByte ⟨CAP.slot 8 x j.val,CAP.slot_lt ..⟩
  simpa only [bne_iff_ne] using eq
def unionBits : List Compact → Nat
  | [] => 0
  | x::xs => x.bits ||| unionBits xs
theorem in_union (gs : List Compact) (j : Lane) : (unionBits gs).testBit j.val=true ↔ ∃ g∈gs,g.bits.testBit j.val=true := by
  induction gs with
  | nil => simp [unionBits]
  | cons g gs ih => simp [unionBits,Nat.testBit_or,ih]
def matchesPlan (gs : List Compact) (r : Nat) := needMask r &&& scattered (unionBits gs) == needMask r
theorem covered_label {gs r} (h : matchesPlan gs r=true) (j : Lane) (use : 2≤FaceRate.label r 0 j.val) :
    ∃ g∈gs,g.bits.testBit j.val=true := by
  have eq := congrArg (fun v : Nat => v.testBit (8*j.val)) (beq_iff_eq.mp h)
  simp only [Nat.testBit_and,needed,decide_eq_true use,Bool.true_and,scatter_bit] at eq
  exact (in_union gs j).mp eq
#print axioms covered_label
end
end T20.FaceRoot
