import T20.GapOrdinary.InnerModel
import T20.GapOrdinary.Order

noncomputable section
namespace T20.GapOrdinary.Enclose
open T20.Crossing (R)
open Gap Bern CAP.Bernstein

def program (w : Witness) (u v t : R) :=
  let rs := denomR u * denomR v
  let rt := denomR u * denomR t
  let st := denomR v * denomR t
  (st * unary w u + rt * unary w v + rs * unary w t).divide 18 -
    (rt * work w u v (pointR t) + st * work w v u (pointR t) +
     rs * work w u t (pointR v) + st * work w t u (pointR v) +
     rs * work w v t (pointR u) + rt * work w t v (pointR u)) -
    rs * denomR t * (Compact.fixedR w + (R.nat 3).divide scale)

theorem scale_pos : 0 < scale := by decide

set_option maxHeartbeats 1600000 in
theorem program_val (w : Witness) (u v t : R) (x y z : ℝ)
    (hu : u.val x y z ∈ Set.Icc (0:ℝ) 1)
    (hv : v.val x y z ∈ Set.Icc (0:ℝ) 1)
    (ht : t.val x y z ∈ Set.Icc (0:ℝ) 1) :
    (program w u v t).val x y z =
       scaled (u.val x y z) * scaled (v.val x y z) * scaled (t.val x y z) *
       slackAt w (point (u.val x y z)) (point (v.val x y z)) (point (t.val x y z))
         (value (u.val x y z)) (value (v.val x y z)) (value (t.val x y z)) := by
  simp only [program, R.val_add, R.val_sub, R.val_mul, R.val_nat,
    R.val_div _ _ (by decide : 0 < 18), R.val_div _ _ scale_pos, Nat.cast_ofNat,
    unary_val _ _ _ _ _ hu, unary_val _ _ _ _ _ hv, unary_val _ _ _ _ _ ht,
    work_val _ _ _ _ _ _ _ hu, work_val _ _ _ _ _ _ _ hv, work_val _ _ _ _ _ _ _ ht,
    point_val, denom_val, Compact.fixed_val, slackAt, error]
  ring

def source (w : Witness) := program w (R.onevar 0) (R.onevar 1) (R.onevar 2)

theorem source_val (w : Witness) {x y z : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (source w).val x y z = scaled x * scaled y * scaled z *
      slackAt w (point x) (point y) (point z) (value x) (value y) (value z) :=
  by
    simpa only [source, R.val_var, show ![x,y,z] (0:Fin 3) = x from rfl,
      show ![x,y,z] (1:Fin 3) = y from rfl, show ![x,y,z] (2:Fin 3) = z from rfl] using
      program_val w (R.onevar 0) (R.onevar 1) (R.onevar 2) x y z
        (by rw [R.val_var]; exact hx) (by rw [R.val_var]; exact hy) (by rw [R.val_var]; exact hz)

def barrier :=
  let x := R.onevar 0
  let y := R.onevar 1
  let z := R.onevar 2
  let a := pointR x
  let b := pointR y
  let c := pointR z
  (denomR x * denomR y * denomR z) * ((a^2 + b^2 + c^2) - R.nat 1 - R.nat 2*a*b*c)

theorem barrier_val (x y z : ℝ) :
    barrier.val x y z = scaled x * scaled y * scaled z * (-det (point x) (point y) (point z)) := by
  simp only [barrier, R.val_add, R.val_sub, R.val_mul, R.val_pow,R.val_nat,Nat.cast_one,
    Nat.cast_ofNat,point_val,denom_val,R.val_var,show ![x,y,z] (0:Fin 3) = x from rfl,
    show ![x,y,z] (1:Fin 3) = y from rfl, show ![x,y,z] (2:Fin 3) = z from rfl]
  unfold det
  ring
#print axioms source_val
#print axioms barrier_val
end T20.GapOrdinary.Enclose
