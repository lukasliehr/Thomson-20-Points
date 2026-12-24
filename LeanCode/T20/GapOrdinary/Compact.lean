import T20.GapOrdinary.Trim

noncomputable section
namespace T20.GapOrdinary.Compact
open T20.Crossing (R)
open Gap Bern CAP.Bernstein

def work (w : Witness) (a b c s : R) :=
  s^3 * core w a b c (argR a) (argR b) + multR w (argR a) * (c - a*b)

theorem work_val (w : Witness) (a b c s : R) (x y z : ℝ)
    (hs : 0 < s.val x y z) (hb : b.val x y z = productAt (s.val x y z)) :
    (work w a b c s).val x y z =
      (s.val x y z)^3 * term w (a.val x y z) (b.val x y z) (c.val x y z) := by
  simp only [work, R.val_add, R.val_sub, R.val_mul, R.val_pow,
    core_val w a b c (arg_val a x y z) (arg_val b x y z),
    mult_val w (arg_val a x y z), term, hb, invChord _ hs]
  rw [mul_add, mul_left_comm ((s.val x y z)^3) (multiplier w (a.val x y z)), inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero 3 hs.ne')]

def pairR (w : Witness) (r : R) :=
  let a := prodR r
  let q := work w a a (R.nat 1) r
  r^2 - (q+q) - R.nat 2 * r^3 * zonalR w a

theorem pair_val (w : Witness) (r : R) (x y z : ℝ) (hr : 0 < r.val x y z) :
    (pairR w r).val x y z = (r.val x y z)^3 * pair w (productAt (r.val x y z)) := by
  simp only [pairR, R.val_add, R.val_sub, R.val_mul, R.val_pow,
    work_val w (prodR r) (prodR r) (R.nat 1) r x y z hr (prod_val r x y z),
    R.val_nat, Nat.cast_one, Nat.cast_ofNat, zonal_val, prod_val, pair, invChord _ hr]
  field_simp

def fixedR (w : Witness) :=
  s52 w.bound + s52 w.tau + (R.nat 20 * Crossing.Code.sigma 16
    (fun k => weightR w k.val)).divide 1140

theorem fixed_val (w : Witness) (x y z : ℝ) :
    (fixedR w).val x y z = bound w + τ w + 20 * mass w / 1140 := by
  simp only [fixedR, R.val_add, s52_val, Int.cast_natCast, R.val_mul, R.val_nat,
    Nat.cast_ofNat, R.val_div _ _ (by decide : 0 < 1140), Crossing.Code.sigma_val,
    weight_val, bound, τ, mass]

/-- The exact unmarked polynomial with the three positive cubed chords cleared. -/
def program (w : Witness) (r s t : R) :=
  let a := prodR r
  let b := prodR s
  let c := prodR t
  let rs := r^3 * s^3
  let rt := r^3 * t^3
  let st := s^3 * t^3
  (st * pairR w r + rt * pairR w s + rs * pairR w t).divide 18 -
    (rt * work w a b c s + st * work w b a c r +
     rs * work w a c b t + st * work w c a b r +
     rs * work w b c a t + rt * work w c b a s) -
    (rs * t^3) * fixedR w

set_option maxHeartbeats 1500000 in
theorem program_val (w : Witness) (r s t : R) (x y z : ℝ)
    (hr : 0 < r.val x y z) (hs : 0 < s.val x y z) (ht : 0 < t.val x y z) :
    (program w r s t).val x y z = (r.val x y z * s.val x y z * t.val x y z)^3 *
      slack w (productAt (r.val x y z)) (productAt (s.val x y z)) (productAt (t.val x y z)) := by
  simp only [program, R.val_add, R.val_sub, R.val_mul, R.val_pow,
    R.val_div _ _ (by decide : 0 < 18), Nat.cast_ofNat, pair_val _ _ _ _ _ hr,
    pair_val _ _ _ _ _ hs, pair_val _ _ _ _ _ ht,
    work_val _ _ _ _ _ _ _ _ hr (prod_val r x y z),
    work_val _ _ _ _ _ _ _ _ hs (prod_val s x y z),
    work_val _ _ _ _ _ _ _ _ ht (prod_val t x y z), prod_val, fixed_val, slack]
  ring

def chart (w : Witness) := program w (chordR 0) (chordR 1) (chordR 2)

theorem chart_val (w : Witness) (x y z : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (chart w).val x y z = (chord x * chord y * chord z)^3 *
      slack w (productAt (chord x)) (productAt (chord y)) (productAt (chord z)) := by
  have e0 : (chordR 0).val x y z = chord x := chord_val 0 x y z
  simpa only [chart, e0, show (chordR 1).val x y z = chord y from chord_val 1 x y z,
      show (chordR 2).val x y z = chord z from chord_val 2 x y z] using
    program_val w (chordR 0) (chordR 1) (chordR 2) x y z
      (e0.symm ▸ chord_pos hx)
      ((show (chordR 1).val x y z = chord y from chord_val 1 x y z).symm ▸ chord_pos hy)
      ((show (chordR 2).val x y z = chord z from chord_val 2 x y z).symm ▸ chord_pos hz)

theorem from_guard {w : Witness} {P : Params} {X Y d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (px : signedIdentity (chart w) P X d = true)
    (py : signedIdentity obstruction P Y e = true) (ok : GuardedSign P X Y) : Ordinary w :=
  fun x y z hx hy hz det0 =>
    let a := coordinate x
    let b := coordinate y
    let c := coordinate z
    have neg : pEval P Y a b c ≤ 0 := by
      have t := (signed_sound_R he py a b c).symm.trans (obstruction_val a b c)
      simpa only [zero_mul] using (div_le_iff₀ (show (0:ℝ)<e by exact_mod_cast he)).mp
        (t.le.trans (neg_nonpos.mpr (by simpa only [a,b,c,product_coordinate hx, product_coordinate hy, product_coordinate hz] using det0)))
    let sx := at_coord hx
    let sy := at_coord hy
    let sz := at_coord hz
    have mul := (div_nonneg (ok a b c sx sy sz neg) (Nat.cast_nonneg d)).trans_eq
      ((signed_sound_R hd px a b c).symm.trans (chart_val w a b c sx.1 sy.1 sz.1))
    have pos := pow_pos (mul_pos (mul_pos (chord_pos sx.1) (chord_pos sy.1)) (chord_pos sz.1)) 3
    by simpa only [a, b, c, product_coordinate hx, product_coordinate hy, product_coordinate hz] using
      (nonneg_of_mul_nonneg_right mul pos)

#print axioms from_guard
end T20.GapOrdinary.Compact
