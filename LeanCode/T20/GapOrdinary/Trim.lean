import T20.GapOrdinary.Guard

/-! Discard only modes whose entire radial basis is provably zero.
The two border slots are left untouched for the marked identities. -/
noncomputable section
namespace T20.GapOrdinary
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val circ circ_val)
open Finset Gap

def emptyMode (b : Block) (m : Mode) :=
  b.par.n - (if m.val=0 then 1 else 2) == 0

theorem dead {b : Block} {m : Mode} (h : emptyMode b m = true) (u : ℝ) :
    basis b m u = 0 := by
  funext i
  simp only [basis, Nat.not_lt_zero, if_false, Pi.zero_apply, show b.par.n - (if m.val=0 then 1 else 2) = 0 from beq_iff_eq.mp h]

def core (w : Witness) (a b z u v : R) :=
  sigma 16 fun m =>
    if emptyMode (block w m) m then R.nat 0
    else circ a b z m.val * dotR (block w m) m u v

theorem core_val (w : Witness) (a b z : R) {u v : R} {x y t : ℝ}
    (hu : u.val x y t = Gap.arg (a.val x y t)) (hv : v.val x y t = Gap.arg (b.val x y t)) :
    (core w a b z u v).val x y t = root w (a.val x y t) (b.val x y t) (z.val x y t) := by
  simp only [core,root,sigma_val]
  refine sum_congr rfl fun i _ => ?_
  split
  case isTrue h => simp [dead h, pairing]
  case isFalse => simp only [R.val_mul, circ_val, dot_val _ _ hu hv]

#print axioms core_val

end T20.GapOrdinary
