import T20.CensusCacheData
import T20.CensusThinTables
namespace T20.PackedCensus.ProfileCache
open CAP CAP.Enum
noncomputable section
def signedRow (n h w : Nat) := allBelow (fun d => Nat.beq (extract w d) (Thin.patterns n h d)) 20
def Valid (n : Nat) (f : Nat → Nat) := ∀ h d, extract (f h) d=Thin.patterns n h d ∨ extract (f h) d=0
theorem empty (d : Nat) : extract 0 d=0 := by unfold extract;split <;> simp [Nat.shiftRight]
theorem leaf {n h w : Nat} (check : signedRow n h w=true) : Valid n (fun k => if Nat.beq k h then w else 0) := by
  intro k d
  dsimp only
  split
  · rename_i e;obtain rfl := Nat.eq_of_beq_eq_true e
    by_cases hd : d<20
    · exact Or.inl (Nat.eq_of_beq_eq_true ((allBelow_iff _ _).mp check d hd))
    · right
      have no := Bool.eq_false_iff.mpr (fun e => hd (Nat.blt_eq.mp e))
      simp [extract,no]
  · exact Or.inr (empty d)
theorem branch {n pivot} {l r : Nat → Nat} (hl : Valid n l) (hr : Valid n r) :
    Valid n (fun k => if k<pivot then l k else r k) := by
  intro k d;dsimp only;split <;> first | exact hl k d | exact hr k d
end
end T20.PackedCensus.ProfileCache
