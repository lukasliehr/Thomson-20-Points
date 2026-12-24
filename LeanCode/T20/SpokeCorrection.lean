import T20.SpokeCosine
namespace T20.Spoke.Render
open Rank Rank.Fraction GeometryC11Majorant CaseGeometry
noncomputable section

def corrPoly (u v w : Fraction) : Fraction :=
  let r := lit 2*(u-v)
  let s := (lit 1556-lit 1000*(u+v)).divBy 1010
  let r2 := r*r
  let r4 := r2*r2
  let s2 := s*s
  let mult := (lit 2477168+lit 13390724959086*r2+lit 40870801937486*r4+
    lit 14285089920824*(r4*r4)+lit 57976489592238*(s2*s2)).divBy (2^48)
  let det := 1 + 2*u*v*w - u*u - v*v - w*w
  let h := (lit (2*798^2)).divBy (1000^2-798^2)
  mult*(det-h*(1-u)*(1-v)*(1-w))

def corr (u v w : ℝ) :=
  let r := 2*(u-v)
  let s := (1556-1000*(u+v))/1010
  let mult := (2477168+13390724959086*r^2+40870801937486*r^4+
    14285089920824*r^8+57976489592238*s^4)/2^48
  mult*supportPoly w v u 0.798

theorem corrNonnegative {u v w : ℝ} (h : 0 ≤ supportPoly w v u 0.798) : 0 ≤ corr u v w := by
  dsimp only [corr]
  exact mul_nonneg (by positivity) h

set_option maxHeartbeats 1200000 in
theorem corrPoly_val (x y z : ℝ) (u v w : Fraction) :
    val x y z (corrPoly u v w) = corr (val x y z u) (val x y z v) (val x y z w) := by
  simp only [corrPoly,corr,add_val,sub_val,mul_val,lit_val,one_val,two_val,
    divBy_val _ _ _ _ (by decide : 0<1010),
    divBy_val _ _ _ _ (by decide : 0<2^48),
    divBy_val _ _ _ _ (by decide : 0<1000^2-798^2)]
  congr 1
  · norm_num;ring
  · unfold supportPoly;norm_num;ring

def adjustment (d : ℕ) : Fraction :=
  if d=8 then corrPoly (sideAt spokeSpan 0) (sideAt spokeSpan 1) (sideAt farSpan 2) else lit 0

theorem adjustment_nonneg {d : ℕ} (u v w : ℝ) (hu : spokeSpan.contains (10*u))
    (hv : spokeSpan.contains (10*v)) (hw : farSpan.contains (10*w))
    (h : d=8 → 0 ≤ supportPoly w v u 0.798) :
    0 ≤ val (spokeSpan.coord (10*u)) (spokeSpan.coord (10*v)) (farSpan.coord (10*w)) (adjustment d) := by
  unfold adjustment;split
  · rename_i eight
    rw [corrPoly_val,sideAt_val,sideAt_val,sideAt_val]
    change 0 ≤ corr (Bern.SpokeCone.arg spokeSpan (spokeSpan.coord (10*u)))
      (Bern.SpokeCone.arg spokeSpan (spokeSpan.coord (10*v))) (Bern.SpokeCone.arg farSpan (farSpan.coord (10*w)))
    rw [Bern.SpokeCone.param (by decide : 0<Bern.width spokeSpan) hu,Bern.SpokeCone.param (by decide : 0<Bern.width spokeSpan) hv,
      Bern.SpokeCone.param (by decide : 0<Bern.width farSpan) hw]
    exact corrNonnegative (h eight)
  · rw [lit_val];norm_num

theorem consecutive {D : T20.Spoke.Data} {P : CAP.Bernstein.Params} {scale X Y Z μ W W' : ℕ}
    {off : ℤ} {den : ℕ} {γ : ℝ}
    (fits : Fits D) (hd : 0<den)
    (q : unitCredit D.d γ ((μ:ℝ)/2^48)-γ ≤ (off:ℝ)/den)
    (cc : Bern.SpokeCone.ConeOK P Y scale spokeSpan spokeSpan farSpan)
    (data : Bern.Spoke.BoxAngle P scale X Y Z μ)
    (poly : bind P X scale W (expr D 2 0 0 spokeSpan spokeSpan farSpan off den - adjustment D.d)=true)
    (cos : bind P Z scale W' cosineExpr=true)
    (u v w : ℝ) (hu : Interval 0.2736 0.778 u) (hv : Interval 0.2736 0.778 v)
    (hw : Interval (-1) 0.778 w) (feas : Feasible u v w) (h : D.d=8 → 0 ≤ supportPoly w v u 0.798) :
    unitCredit D.d γ ((μ:ℝ)/2^48) - (γ+((μ:ℝ)/2^48)*CaseGeometry.angle w u v) ≤ D.slack 2 0 0 u v w := by
  have x : spokeSpan.contains (10*u) := by
    unfold Interval at hu; norm_num [spokeSpan,Bern.Span.contains]; constructor <;> linarith only [hu.1,hu.2]
  have y : spokeSpan.contains (10*v) := by
    unfold Interval at hv; norm_num [spokeSpan,Bern.Span.contains]; constructor <;> linarith only [hv.1,hv.2]
  have z : farSpan.contains (10*w) := by
    unfold Interval at hw; norm_num [farSpan,Bern.Span.contains]; constructor <;> linarith only [hw.1,hw.2]
  have line := charge hd fits (by decide : 0<Bern.width spokeSpan) (by decide : 0<Bern.width farSpan)
    x y z cc data _ (adjustment_nonneg u v w x y z h) poly (majorant cos u v w x y z) hu hv hw feas
  linarith only [line,q]
#print axioms consecutive
end
end T20.Spoke.Render
