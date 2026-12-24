import T20.GeometryValCompact
import T20.GeometryValTotals
open Finset
noncomputable section
namespace T20.Valence
open T20.Inner Separation Rank
structure Mark where
  slope : ℕ
  millis : ℕ

namespace Mark
variable (M : Mark)
def price : ℝ := M.slope/2^48
def mean : ℝ := M.millis/1000
def fee (a b : Cl) (u : ℝ) := if a=2 ∧ b=0 then M.price*(u-M.mean)/18 else 0
def charges (a b c : Cl) (u v w : ℝ) := M.fee a b u + M.fee a c v + M.fee b c w
def Checked (D : Data) (a b c : Cl) : Prop :=
  ∀ (Y : Config), admissible Y → ∀ i j k,
    (D.spans (edge a b)).contains (gram Y i j) →
    (D.spans (edge a c)).contains (gram Y i k) →
    (D.spans (edge b c)).contains (gram Y j k) →
    M.charges a b c (gram Y i j) (gram Y i k) (gram Y j k) ≤ D.slack a b c (gram Y i j) (gram Y i k) (gram Y j k)
structure Valid (D : Data) : Prop where
  inv : ∀ t ∈ Set.Icc (-1:ℝ) 0.778, |D.inv.approx t-(Real.sqrt (2-2*t))⁻¹^3| ≤ D.inv.loss
  radial : ∀ a b : Cl, ¬(a=2 ∧ b=2) → ∀ t ∈ Set.Icc (-1:ℝ) 0.778,
    (D.rad (edge a b)).approx t-(D.rad (edge a b)).loss ≤
      (1-(1+t)*(D.weight a b t+D.weight b a t)/2)*(Real.sqrt (2-2*t))⁻¹
  both : M.Checked D 2 0 0
  first : M.Checked D 2 0 1
  neither : M.Checked D 2 1 1
  ordinary : M.Checked D 1 1 1

open Rank.Fraction
def fraction (a b : Cl) (u : Fraction) := if a=2 ∧ b=0 then
  (((lit M.slope).divBy (2^48))*(u-(lit M.millis).divBy 1000)).divBy 18 else 0
theorem v_fee (x y z : ℝ) (a b : Cl) (u : Fraction) :
    val x y z (M.fraction a b u)=M.fee a b (val x y z u) := by
  by_cases h : a=2 ∧ b=0
  · simp only [fraction,fee,if_pos h,divBy_val _ _ _ _ (by decide : 0<18),divBy_val _ _ _ _ (by decide : 0<1000),
      divBy_val _ _ _ _ (by decide : 0<2^48),mul_val,sub_val,lit_val,Int.cast_natCast,price,mean,Nat.cast_ofNat,Nat.cast_pow]
  · simpa only [fraction,fee,if_neg h] using zero_val x y z

def residual (D : Data) (a b c : Cl) :=
  let u := Render.side D a b 0
  let v := Render.side D a c 1
  let w := Render.side D b c 2
  Compact.slack D a b c-(M.fraction a b u+M.fraction a c v+M.fraction b c w)

open CAP.Bernstein
def test (D : Data) (a b c : Cl) (W : ℕ) (P : Params) (t scale : ℕ) : Bool :=
  let f := M.residual D a b c
  let g := Nat.gcd f.den scale
  Compact.front W P t && f.liftOk (Wide.wide W P) (Wide.table W P t) (f.den/g) (scale/g)

theorem sound (D : Data) {a b c : Cl} {W : ℕ} {P : Params} {t sc : ℕ}
    (hf : Render.Fits D) (h : M.test D a b c W P t sc=true)
    (hg : Bern.GramValid P t (D.spans (edge a b)) (D.spans (edge a c)) (D.spans (edge b c))) :
    M.Checked D a b c := by
  intro Y ha i j k hu hv hw
  simp only [test,Compact.front,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  have hh := lift_sound _ _ _ h.2 ((hg Y ha i j k hu hv hw).trans_eq
    (Wide.evals h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 _ _ _).symm)
  apply sub_nonneg.mp
  simpa only [residual,sub_val,add_val,v_fee,Compact.slack_val D _ _ _ hf,Render.v_slack _ _ _ D hf a b c,
    Render.v_side, show ∀ x y z : ℝ, (![x,y,z]:Fin 3→ℝ) 0 = x from fun _ _ _ => rfl,
    show ∀ x y z : ℝ, (![x,y,z]:Fin 3→ℝ) 1 = y from fun _ _ _ => rfl,
    show ∀ x y z : ℝ, (![x,y,z]:Fin 3→ℝ) 2 = z from fun _ _ _ => rfl,charges,
    (Bern.Span.param (hf.hw _) hu).2,(Bern.Span.param (hf.hw _) hv).2,(Bern.Span.param (hf.hw _) hw).2] using hh
end Mark
end T20.Valence
