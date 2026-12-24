import T20.Gap.Slabs
import T20.GapOrdinary.Low
import T20.GapOrdinary.Short
namespace T20.Gap.Marked
open T20.Crossing (R)
open T20.GapOrdinary
noncomputable section

/-- Transport the univariate radial identity to each of the narrower chord intervals. -/
def restore (r : R) := (R.nat 1000*r-R.nat 666).divide 1334

theorem restore_val (r : R) (x y z : ℝ) : chord ((restore r).val x y z) = r.val x y z := by
  rw [restore,R.val_div _ _ (by decide : 0 < 1334),R.val_sub,R.val_mul]
  simp only [chord,R.val_nat,Nat.cast_ofNat]
  ring

theorem radial_refine {w : Witness} {u : Radial.Table} (h : u.check w = true)
    (r : R) (x y z : ℝ) (hr : 0 < r.val x y z) :
    (u.eval (restore r)).val x y z = (Compact.pairR w r).val x y z := by
  let q := (restore r).val x y z
  have he : chord q = r.val x y z := restore_val r x y z
  have eq := Radial.Table.correct h 0 q 0 0 (show 0 < chord q by rw [he];exact hr)
  change _ = chord q ^3 * pair w (productAt (chord q)) at eq
  rw [he,← Compact.pair_val w r x y z hr] at eq
  simpa only [Radial.Table.eval,R.val_div _ _ u.pos,T20.Crossing.Code.horner_val,
    R.val_var,Matrix.cons_val_zero,q] using eq

def reroot (w : Witness) (u : Radial.Table) (r s c : R) :=
  let a := prodR r
  let b := prodR s
  let t := prodR c
  let rs := r^3*s^3
  let rt := r^3*c^3
  let st := s^3*c^3
  (st*u.small (restore r) + rt*u.small (restore s) + rs*u.small (restore c)).divide 18 -
    (rt*Compact.work w a b t s + st*Compact.work w b a t r +
     rs*Tall.work w a t b c + st*Compact.work w t a b r +
     rs*Tall.work w b t a c + rt*Compact.work w t b a s) -
    (rs*c^3)*Compact.fixedR w

theorem reroot_ok {w : Witness} {u : Radial.Table} (h : u.check w = true) (r s c : R) :
    Unmarked w r s c (reroot w u r s c) := by
  intro x y z hr hs hc
  rw [← Compact.program_val w r s c x y z hr hs hc]
  simp only [reroot, Compact.program,R.val_add,R.val_sub,R.val_mul,
    R.val_div _ _ (by decide : 0 < 18),Tall.work_eq,Radial.Table.small_eq,radial_refine h r _ _ _ hr,
    radial_refine h s _ _ _ hs,radial_refine h c _ _ _ hc]

#print axioms reroot_ok
end
end T20.Gap.Marked
