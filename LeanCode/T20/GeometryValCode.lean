import T20.GeometryValRender

noncomputable section
namespace T20.Valence.Render
open T20.Inner Rank Rank.Fraction Curves Finset T20.Separation

variable (x y z : ℝ) (D : Data)

def extra (a : Cl) (u : Fraction) :=
  let b := D.spans a
  sc (D.transfer a) (2 * (times1000 u - lit b.l).divBy (Bern.width b).toNat - 1)

theorem v_extra (hw : ∀ e, 0 < Bern.width (D.spans e)) (a : Cl) (u : Fraction) :
    val x y z (extra D a u) = D.extra a (val x y z u) := by
  rw [extra, v_sc, sub_val, one_val, mul_val, two_val,
    divBy_val _ _ _ _ (show 0 < (Bern.width (D.spans a)).toNat by have := hw a; omega), sub_val, v_times1000, lit_val,
    Data.extra, Bern.Span.coord]
  rw [show ((Bern.width (D.spans a)).toNat:ℝ) = Bern.width (D.spans a) by
      exact_mod_cast Int.toNat_of_nonneg (hw a).le]

def qty (b c : Cl) : Fraction :=
  (if c = 0 then lit 18 else 0) - (lit D.d - if b = 0 then 1 else 0)

theorem v_qty (b c : Cl) :
    val x y z (qty D b c) = D.coeff b c := by
  simp only [qty, Data.coeff, sub_val, apply_ite (val x y z),
    lit_val, zero_val, one_val, Int.cast_ofNat, Int.cast_natCast]

def share (a b c : Cl) (u : Fraction) :=
  if a = 2 then (basic D a b u - zone D a b u - qty D b c * extra D b u).divBy 18
  else if c = 2 then extra D 2 u + zone D 1 1 u - zone D a b u
  else (basic D a b u - extra D 2 u - zone D 1 1 u).divBy 17

theorem v_share (hw : ∀ e, 0 < Bern.width (D.spans e)) (hr : ∀ e, (D.rad e).lo < (D.rad e).hi)
    (a b c : Cl) (u : Fraction) :
    val x y z (share D a b c u) = D.share a b c (val x y z u) := by
  simp only [share, Data.share, apply_ite (val x y z), divBy_val _ _ _ _ (by decide : 0 < 18),
    divBy_val _ _ _ _ (by decide : 0 < 17), Nat.cast_ofNat, add_val, sub_val, mul_val,
    v_basic _ _ _ _ hr, v_zone, v_qty, v_extra _ _ _ _ hw]

def constant (a b c : Cl) := (lit (D.c (cas a b c))).divBy (2^48)

def side (a b : Cl) (i : Fin 3) : Fraction :=
  let r := D.spans (edge a b)
  (lit r.l + lit (Bern.width r) * var i).divBy 1000

theorem v_side (a b : Cl) (i : Fin 3) :
    val x y z (side D a b i) = Bern.arg (D.spans (edge a b)) (![x,y,z] i) := by
  simp only [side, divBy_val _ _ _ _ (by decide : 0 < 1000), add_val, mul_val,
    lit_val, var_val, Nat.cast_ofNat, Bern.arg]

def slack (a b c : Cl) : Fraction :=
  let u := side D a b 0
  let v := side D a c 1
  let w := side D b c 2
  share D a b c u + share D a c b v + share D b c a w - mixed D a b c u v w - constant D a b c

structure Fits : Prop where
  hw : ∀ e, 0 < Bern.width (D.spans e)
  hr : ∀ e, (D.rad e).lo < (D.rad e).hi
  hi : D.inv.lo < D.inv.hi

theorem v_slack (h : Fits D) (a b c : Cl) :
    val x y z (slack D a b c) = D.slack a b c (Bern.arg (D.spans (edge a b)) x)
      (Bern.arg (D.spans (edge a c)) y) (Bern.arg (D.spans (edge b c)) z) := by
  simp only [slack, add_val, sub_val, v_share _ _ _ _ h.hw h.hr, v_mixed _ _ _ _ h.hi, v_side,
    constant, divBy_val _ _ _ _ (by decide : 0 < 2^48), lit_val,
    Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast, Data.slack, Data.constant]
  rfl

open CAP.Bernstein

def checks (a b c : Cl) (P : Params) (p scale : ℕ) : Bool :=
  let f := slack D a b c
  let g := Nat.gcd f.den scale
  f.liftOk P p (f.den/g) (scale/g)

theorem checked (h : Fits D) (a b c : Cl) {P : Params} {p scale : ℕ}
    (he : checks D a b c P p scale = true)
    (hg : Bern.GramValid P p (D.spans (edge a b)) (D.spans (edge a c)) (D.spans (edge b c))) :
    D.Checked a b c := by
  intro Y ha i j k hu hv hw
  have hs := hg Y ha i j k hu hv hw
  have hf := lift_sound _ _ _ (a := slack D a b c) (P:=P) (data:=p)
    (c:=(slack D a b c).den / Nat.gcd (slack D a b c).den scale)
    (d:=scale / Nat.gcd (slack D a b c).den scale) he hs
  simpa only [v_slack _ _ _ D h a b c, (Bern.Span.param (h.hw _) hu).2,
    (Bern.Span.param (h.hw _) hv).2, (Bern.Span.param (h.hw _) hw).2] using hf

end T20.Valence.Render

namespace T20.Valence
open Render

theorem low_fits : Fits low := by
  constructor <;> decide +kernel
theorem high_fits : Fits high := by
  constructor <;> decide +kernel
theorem seven_fits : Fits seven := by
  constructor <;> decide +kernel
end T20.Valence
