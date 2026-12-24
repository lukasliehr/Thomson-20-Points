import T20.GapOrdinary.Code

/-! Clear the reciprocal chords before checking a polynomial identity. -/
noncomputable section
namespace T20.GapOrdinary
open T20.Crossing (R)
open Gap

def productAt (r : ℝ) := 1 - r^2 / 2
def prodR (r : R) := R.nat 1 - (r^2).divide 2
def argR (u : R) := (R.nat 1000 * u + R.nat 111).divide 889

@[simp] theorem prod_val (r : R) (x y z : ℝ) :
    (prodR r).val x y z = productAt (r.val x y z) := by
  simp only [prodR, R.val_sub, R.val_nat, Nat.cast_one,
    R.val_div _ _ (by decide : 0 < 2), R.val_pow, Nat.cast_ofNat, productAt]

@[simp] theorem arg_val (u : R) (x y z : ℝ) :
    (argR u).val x y z = Gap.arg (u.val x y z) := by
  simp only [argR, R.val_div _ _ (by decide : 0 < 889), R.val_add,
    R.val_mul, R.val_nat, Nat.cast_ofNat, Gap.arg]

theorem invChord (r : ℝ) (hr : 0 < r) : Gap.f (productAt r) = r⁻¹ := by
  rw [Gap.f, productAt, show 2-2*(1-r^2/2)=r^2 by ring, Real.sqrt_sq hr.le]

def work (w : Witness) (a b c s : R) :=
  s^3 * rootR w a b c (argR a) (argR b) + multR w (argR a) * (c - a*b)

theorem work_val (w : Witness) (a b c s : R) (x y z : ℝ)
    (hs : 0 < s.val x y z) (hb : b.val x y z = productAt (s.val x y z)) :
    (work w a b c s).val x y z =
      (s.val x y z)^3 * term w (a.val x y z) (b.val x y z) (c.val x y z) := by
  simp only [work, R.val_add, R.val_sub, R.val_mul, R.val_pow,
    root_val w a b c (arg_val a x y z) (arg_val b x y z),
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

#print axioms program_val

end T20.GapOrdinary
