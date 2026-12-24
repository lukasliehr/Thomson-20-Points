import T20.GeometryValWide
import T20.SepRootedSums

/-! Section 6 with repeated angular terms evaluated once. -/
noncomputable section
namespace T20.Valence.Compact
open Rank Rank.Fraction T20.Inner Render

theorem q_symm (u v w : ℝ) (k : ℕ) : Q k u v w = Q k v u w :=
  Separation.tangent_symm u v w k

variable (D : Data) (x y z : ℝ)

theorem angular_sym (a b c : Cl) (u v w : ℝ) :
    D.angular a c b v u w = D.angular a b c u v w := by
  simp only [Data.angular, q_symm v u w, mul_comm]

def both (a b c : Cl) (u v w : Fraction) :=
  2 * angular D a b c u v w + Render.force D a b u v w + Render.force D a c v u w

theorem both_val (h : Render.Fits D) (a b c : Cl) (u v w : Fraction) :
    val x y z (both D a b c u v w) =
      D.term a b c (val x y z u) (val x y z v) (val x y z w) +
      D.term a c b (val x y z v) (val x y z u) (val x y z w) := by
  simp only [both, Render.force, add_val, mul_val, sub_val, two_val, v_sc, v_arg, v_approx _ _ _ _ h.hi,
    v_norm, v_angular, v_loss, Data.term, Data.force, Data.weight, angular_sym D a b c]
  ring

def mixed (a b c : Cl) (u v w : Fraction) :=
  both D a b c u v w + both D b a c u w v + both D c a b v w u

theorem mixed_val (h : Render.Fits D) (a b c : Cl) (u v w : Fraction) :
    val x y z (mixed D a b c u v w) =
      D.mixed a b c (val x y z u) (val x y z v) (val x y z w) := by
  simp only [mixed, Data.mixed, add_val, both_val D _ _ _ h, add_assoc]

def slack (a b c : Cl) : Fraction :=
  let u := side D a b 0
  let v := side D a c 1
  let w := side D b c 2
  share D a b c u + share D a c b v + share D b c a w - mixed D a b c u v w - constant D a b c

theorem slack_val (h : Fits D) (a b c : Cl) :
    val x y z (slack D a b c) = val x y z (Render.slack D a b c) := by
  simp only [slack, Render.slack, sub_val, mixed_val D x y z h, v_mixed x y z D h.hi]

open CAP.Bernstein Separation.Poly

def front (W : ℕ) (P : Params) (p : ℕ) : Bool :=
  Nat.ble 1 P.V && Nat.blt P.aH W && Nat.ble (cube P.n) (2^14) && dataOk P p

def check (a b c : Cl) (W : ℕ) (P : Params) (p scale : ℕ) : Bool :=
  let f := slack D a b c
  let g := Nat.gcd f.den scale
  front W P p && f.liftOk (Wide.wide W P) (Wide.table W P p) (f.den/g) (scale/g)

theorem sound {a b c : Cl} {W : ℕ} {P : Params} {p scale : ℕ}
    (h : Fits D) (ht : check D a b c W P p scale = true)
    (hg : Bern.GramValid P p (D.spans (edge a b)) (D.spans (edge a c)) (D.spans (edge b c))) :
    D.Checked a b c := by
  intro Y ha i j k hu hv hw
  simp only [check, front, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at ht
  have hv' := lift_sound _ _ _ ht.2 ((hg Y ha i j k hu hv hw).trans_eq
    (Wide.evals ht.1.1.1.1 ht.1.1.1.2 ht.1.1.2 ht.1.2 _ _ _).symm)
  simpa only [slack_val D _ _ _ h, v_slack _ _ _ D h a b c, (Bern.Span.param (h.hw _) hu).2,
    (Bern.Span.param (h.hw _) hv).2, (Bern.Span.param (h.hw _) hw).2] using hv'

end T20.Valence.Compact

