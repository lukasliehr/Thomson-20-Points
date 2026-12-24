import T20.GapOrdinary.Chart
import T20.V16.Signed
import T20.SepBernBox

noncomputable section
namespace T20.GapOrdinary
open T20.Crossing (R)
open T20.CrossStretch T20.Separation.Poly CAP.Bernstein Gap Bern

def signedIdentity (a : R) (P : Params) (data d : ℕ) :=
  signedCheck P data (stretch d a.den)
    (T20.Separation.Poly.Expr.lit (stretch a.den d) * a.num)

theorem signed_sound_R {a : R} {P : Params} {data d : ℕ} (hd : 0 < d)
    (h : signedIdentity a P data d = true) (x y z : ℝ) :
    a.val x y z = pEval P data x y z / (d:ℝ) :=
  R.agreesR_sound hd (signed_sound h) x y z

def obstruction : R :=
  let a := prodR (chordR 0)
  let b := prodR (chordR 1)
  let c := prodR (chordR 2)
  a^2 + b^2 + c^2 - R.nat 1 - R.nat 2 * a * b * c

theorem obstruction_val (x y z : ℝ) :
    obstruction.val x y z =
      -det (productAt (chord x)) (productAt (chord y)) (productAt (chord z)) := by
  simp only [obstruction, R.val_sub, R.val_mul, R.val_add, R.val_nat, R.val_pow, Nat.cast_one,
    Nat.cast_ofNat, prod_val, show (chordR 0).val x y z = chord x from chord_val 0 x y z,
    show (chordR 1).val x y z = chord y from chord_val 1 x y z,
    show (chordR 2).val x y z = chord z from chord_val 2 x y z, det]
  ring

theorem from_check {w : Witness} {P : Params} {X Y d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (px : signedIdentity (chart w) P X d = true)
    (py : signedIdentity obstruction P Y e = true) (ok : Sign P X Y) : Ordinary w :=
  ordinary (fun x y z hx hy hz h =>
    have neg : pEval P Y x y z ≤ 0 := by
      have t := (signed_sound_R he py x y z).symm.trans (obstruction_val x y z)
      simpa only [zero_mul] using
        (div_le_iff₀ (show (0:ℝ) < e by exact_mod_cast he)).mp (t.le.trans (neg_nonpos.mpr h))
    (signed_sound_R hd px x y z).symm ▸
      div_nonneg (ok x y z hx hy hz neg) (Nat.cast_nonneg _))

#print axioms from_check

end T20.GapOrdinary
