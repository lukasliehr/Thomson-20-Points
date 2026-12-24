import T20.GapOrdinary.Order
import T20.GapOrdinary.LeanChart

noncomputable section
namespace T20.GapOrdinary
open CAP.Bernstein Gap Bern

theorem from_small_order {w : Witness} {u : Radial.Table} (h : u.check w = true)
    {P : Params} {X Y d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (px : signedIdentity (LeanChart.source w u) P X d = true)
    (py : signedIdentity obstruction P Y e = true)
    (ok : OrderedSign P X Y) : Ordinary w := by
  have sorted (x y z : ℝ) (xy : x ≤ y) (yz : y ≤ z) : Claim w x y z := by
    intro hx hy hz det0
    exact
      have neg : pEval P Y x y z ≤ 0 := by
        simpa only [zero_mul] using
          (div_le_iff₀ (show (0:ℝ)<e by exact_mod_cast he)).mp
            (((signed_sound_R he py x y z).symm.trans (obstruction_val x y z)).le.trans
              (neg_nonpos.mpr det0))
      have mul := (div_nonneg (ok x y z xy yz hx hy hz neg) (Nat.cast_nonneg d)).trans_eq
        ((signed_sound_R hd px x y z).symm.trans
          ((LeanChart.eval_eq h x y z hy.1 hz.1).trans (Compact.chart_val w x y z hx.1 hy.1 hz.1)))
      nonneg_of_mul_nonneg_right mul
        (pow_pos (mul_pos (mul_pos (chord_pos hx.1) (chord_pos hy.1)) (chord_pos hz.1)) _)
  exact fun x y z hx hy hz hd0 =>
    have hd1 : 0 ≤ det (axis (coordinate x)) (axis (coordinate y)) (axis (coordinate z)) := by
      simpa only [axis, product_coordinate hx, product_coordinate hy, product_coordinate hz] using hd0
    by simpa only [axis, product_coordinate hx, product_coordinate hy, product_coordinate hz] using
      (unorder sorted _ _ _ (at_coord hx) (at_coord hy) (at_coord hz) hd1)

#print axioms from_small_order

end T20.GapOrdinary
