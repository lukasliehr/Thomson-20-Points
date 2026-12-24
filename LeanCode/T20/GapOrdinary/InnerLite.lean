import T20.GapOrdinary.InnerOrder

noncomputable section
namespace T20.GapOrdinary.Enclose
open Gap Bern CAP.Bernstein T20.Separation.Poly
open T20.Crossing (R)
open T20.Crossing.Code (horner_val)
open T20.GapOrdinary.Radial (Table)

def checkUnary (t : Table) (w : Witness) :=
  signedCheck R.zeroParams 0 0 (unary w (R.onevar 0) - t.eval (R.onevar 0)).num

theorem restore {w : Witness} {t : Table} (h : checkUnary t w = true)
    (i : Fin 3) (x y z : ℝ) (hu : ![x,y,z] i ∈ Set.Icc (0:ℝ) 1) :
    (t.small (R.onevar i)).val x y z = (unary w (R.onevar i)).val x y z := by
  have Z := R.zero_sound (a:=unary w (R.onevar 0) - t.eval (R.onevar 0))
    (signed_sound h) (![x,y,z] i) 0 0
  have H : (R.onevar i).val x y z ∈ Set.Icc (0:ℝ) 1 := by rw [R.val_var]; exact hu
  have H0 : (R.onevar 0).val (![x,y,z] i) 0 0 ∈ Set.Icc (0:ℝ) 1 := by rw [R.val_var]; exact hu
  rw [R.val_sub,sub_eq_zero,unary_val w _ _ _ _ H0] at Z
  rw [Table.small_eq, unary_val w _ _ _ _ H]
  simpa only [Table.eval,R.val_div _ _ t.pos,horner_val,R.val_var,Matrix.cons_val_zero] using Z.symm

def alternate (w : Witness) (p : Table) :=
  let u := R.onevar 0
  let v := R.onevar 1
  let t := R.onevar 2
  let rs := denomR u * denomR v
  let rt := denomR u * denomR t
  let st := denomR v * denomR t
  (st * p.small u + rt * p.small v + rs * p.small t).divide 18 -
    (rt * work w u v (pointR t) + st * work w v u (pointR t) +
     rs * work w u t (pointR v) + st * work w t u (pointR v) +
     rs * work w v t (pointR u) + rt * work w t v (pointR u)) -
    rs * denomR t * (Compact.fixedR w + (R.nat 3).divide scale)

theorem alternate_val {w : Witness} {t : Table} (h : checkUnary t w = true)
    {x y z : ℝ} (hx : UnitI x) (hy : UnitI y) (hz : UnitI z) :
    (alternate w t).val x y z = (source w).val x y z := by
  simp only [alternate,source,program,R.val_sub,R.val_div _ _ (by decide : 0 < 18),
    R.val_add,R.val_mul,restore h 0 x y z hx,restore h 1 x y z hy,restore h 2 x y z hz]

theorem apply_alternate {w : Witness} {t : Table} (ht : checkUnary t w = true) (hs : Small w)
    {P : Params} {X Y d : ℕ} (hd : 0 < d)
    (px : signedIdentity (alternate w t) P X d = true)
    (py : signedIdentity barrier P Y d = true)
    (ok : OrderedSign P X Y) : Ordinary w := by
  have sorted (x y z : ℝ) (xy : x ≤ y) (yz : y ≤ z) : Claim w x y z := by
    intro hx hy hz h
    have pos := mul_pos (mul_pos (scaled_pos hx) (scaled_pos hy)) (scaled_pos hz)
    have neg : pEval P Y x y z ≤ 0 := by
      simpa only [zero_mul] using
        (div_le_iff₀ (show (0:ℝ)<d by exact_mod_cast hd)).mp
          (((signed_sound_R hd py x y z).symm.trans (barrier_val x y z)).le.trans
            (mul_nonpos_of_nonneg_of_nonpos pos.le (neg_nonpos.mpr h)))
    have sign := (div_nonneg (ok x y z xy yz hx hy hz neg) (Nat.cast_nonneg d)).trans_eq
      ((signed_sound_R hd px x y z).symm.trans ((alternate_val ht hx hy hz).trans (source_val w hx hy hz)))
    exact (nonneg_of_mul_nonneg_right sign pos).trans (surrogate hs hx hy hz)
  intro x y z hx hy hz h
  have orderedAll := unorder sorted (coord x) (coord y) (coord z)
    (coord_mem hx) (coord_mem hy) (coord_mem hz)
  simpa only [coord_point] using orderedAll (by simpa only [coord_point] using h)
#print axioms apply_alternate
end T20.GapOrdinary.Enclose
