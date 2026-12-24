import T20.Rank.BulkHigh
namespace T20.Rank.Bulk
open FaceTile Tile RankAngles Shares Dihedral128
noncomputable section

theorem trim_slot (w n k : ℕ) (h : k<n) :
    FacePilot.slot (trim w (32*n)) 32 k = FacePilot.slot w 32 k := by
  have eq : 32*n=k*32+32*(n-k) := by omega
  unfold FacePilot.slot trim
  rw [eq,Nat.pow_add,Nat.shiftRight_eq_div_pow,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega)),Nat.shiftRight_eq_div_pow]

theorem trim_signed (w n k : ℕ) (h : k<n) :
    FacePilot.signed (trim w (32*n)) 32 k = FacePilot.signed w 32 k := by
  simp only [FacePilot.signed,trim_slot w n k h]

theorem shifted (w n j k : ℕ) (h : k<n) :
    FacePilot.signed (window w n j) 32 k = FacePilot.signed w 32 (j*n+k) := by
  rw [window,trim_signed _ n k h]
  have eq : (j*n+k)*32 = 32*n*j + k*32 := by ring
  simp only [FacePilot.signed,FacePilot.slot,eq,Nat.shiftRight_add]
  rfl

theorem planes_signed (w k : ℕ) : Dihedral.Planes.signed w k = FacePilot.signed w 32 k := by
  have e : (4294967295:ℕ) = 2^32-1 := by decide
  simp only [Dihedral.Planes.signed,e,Nat.and_two_pow_sub_one_eq_mod,FacePilot.signed,
    FacePilot.slot,mul_comm k 32]
  rfl

theorem fine_signed (w k : ℕ) : FineCells.signed w k = FacePilot.signed w 32 k := by
  simp only [FineCells.signed,Support8.readI32,Nat.and_two_pow_sub_one_eq_mod,FacePilot.signed,
    FacePilot.slot,mul_comm k 32]

theorem angle_lower (w k a : ℕ) :
    FacePilot.signed w 32 (k*16+a) ≤ (GridAngle.angularWord w k a:ℤ) := by
  simp only [GridAngle.angularWord,Nat.and_two_pow_sub_one_eq_mod,FacePilot.signed,FacePilot.slot,
    mul_comm k 16,mul_comm (16*k+a) 32]
  split <;> omega

#print axioms shifted
#print axioms angle_lower
end
end T20.Rank.Bulk
