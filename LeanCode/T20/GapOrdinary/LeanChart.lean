import T20.GapOrdinary.Tall
import T20.GapOrdinary.Short
import T20.GapOrdinary.Rebase

noncomputable section
namespace T20.GapOrdinary.LeanChart
open T20.Crossing (R)
open CAP.Bernstein Gap Bern

def source (w : Witness) (u : Radial.Table) :=
  let r := chordR 0
  let s := chordR 1
  let t := chordR 2
  let a := prodR r
  let b := prodR s
  let c := prodR t
  let rs := r^3 * s^3
  let rt := r^3 * t^3
  let st := s^3 * t^3
  (st * Compact.pairR w r + rt * u.small (R.onevar 1) + rs * u.small (R.onevar 2)).divide 18 -
    (rt * Compact.work w a b c s + st * Compact.work w b a c r +
     rs * Tall.work w a c b t + st * Compact.work w c a b r +
     rs * Tall.work w b c a t + rt * Compact.work w c b a s) -
    (rs * t^3) * Compact.fixedR w

theorem restored {u : Radial.Table} {w : Witness} (h : u.check w = true)
    (i : Fin 3) (x y z : ℝ) (hp : 0 < chord (![x,y,z] i)) :
    (u.eval (R.onevar i)).val x y z = (Compact.pairR w (chordR i)).val x y z := by
  rw [Radial.Table.correct h i x y z hp,
    Compact.pair_val w (chordR i) x y z ((chord_val i x y z).symm ▸ hp), chord_val]

theorem eval_eq {u : Radial.Table} {w : Witness} (h : u.check w = true)
    (x y z : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (source w u).val x y z = (Compact.chart w).val x y z := by
  simp only [source, Compact.chart, Compact.program, R.val_add, R.val_sub, R.val_mul,
    R.val_div _ _ (by decide : 0 < 18), Tall.work_eq, Radial.Table.small_eq,
    restored h 1 x y z (chord_pos hy), restored h 2 x y z (chord_pos hz)]

#print axioms eval_eq
end T20.GapOrdinary.LeanChart
