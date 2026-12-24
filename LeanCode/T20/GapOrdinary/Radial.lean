import T20.GapOrdinary.Compact

/-! Prove a univariate polynomial table once at the least significant
Kronecker coordinate. The Horner code can then be used on any axis. -/
noncomputable section
namespace T20.GapOrdinary.Radial
open T20.Crossing (R)
open T20.Crossing.Code (horner horner_val)
open T20.Separation.Poly Gap

structure Table where
  num : List ℤ
  den : ℕ
  pos : 0 < den

def Table.eval (c : Table) (u : R) := (horner u c.num).divide c.den

def Table.check (c : Table) (w : Witness) :=
  signedCheck R.zeroParams 0 0 (Compact.pairR w (chordR 0) - c.eval (R.onevar 0)).num

theorem Table.correct {c : Table} {w : Witness} (h : c.check w = true)
    (i : Fin 3) (x y z : ℝ) (hp : 0 < chord (![x,y,z] i)) :
    (c.eval (R.onevar i)).val x y z =
      chord (![x,y,z] i)^3 * pair w (productAt (chord (![x,y,z] i))) := by
  have Z := R.zero_sound (a:=Compact.pairR w (chordR 0) - c.eval (R.onevar 0))
    (signed_sound h) (![x,y,z] i) 0 0
  rw [R.val_sub, sub_eq_zero, Compact.pair_val _ _ _ _ _
      (show 0 < (chordR 0).val (![x,y,z] i) 0 0 from
        ((show (chordR 0).val (![x,y,z] i) 0 0 = chord (![x,y,z] i) from chord_val _ _ _ _).symm ▸ hp))] at Z
  simpa only [Table.eval, R.val_div _ _ c.pos, horner_val, R.val_var, chord_val, Matrix.cons_val_zero] using Z.symm

#print axioms Table.correct

end T20.GapOrdinary.Radial
