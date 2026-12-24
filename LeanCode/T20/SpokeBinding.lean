import T20.SpokeRender
import T20.SpokeBox
namespace T20.Spoke.Render
open T20.Rank Fraction CAP.Bernstein T20.Separation.Poly
open T20.Valence
noncomputable section

def bind (P : Params) (data scale W : ℕ) (f : Fraction) : Bool :=
  let g := Nat.gcd f.den scale
  let c := f.den/g; let d := scale/g
  Compact.front W P data && decide (0<scale ∧ 0<c ∧ 0<d ∧ c*scale=d*f.den) &&
    f.liftOk (Wide.wide W P) (Wide.table W P data) c d

theorem bind_eq {P : Params} {data scale W : ℕ} {f : Fraction} (h : bind P data scale W f=true)
    (x y z : ℝ) : pEval P data x y z / scale = val x y z f := by
  simp only [bind,Compact.front,Fraction.liftOk,Bool.and_eq_true_iff,Nat.blt_eq,Nat.ble_eq,decide_eq_true_eq] at h
  let g := Nat.gcd f.den scale
  let c := f.den/g; let d := scale/g
  have eq := Separation.Poly.check_sound h.2.2 x y z
  obtain ⟨⟨⟨⟨pv,hv⟩,hm⟩,hd⟩,⟨ps,pc,pd,sc⟩⟩ := h.1
  rw [Wide.evals pv hv hm hd] at eq
  simp only [Expr.v_mul,Expr.v_lit] at eq
  change d * f.num.value x y z=(c:ℝ)*pEval P data x y z at eq
  have e : (c:ℝ)*scale=(d:ℝ)*f.den := by exact_mod_cast sc
  have dr : 0<(d:ℝ) := by exact_mod_cast pd
  have fr : 0<(f.den:ℝ) := by exact_mod_cast f.pos
  have sr : 0<(scale:ℝ) := by exact_mod_cast ps
  unfold val
  apply (div_eq_div_iff sr.ne' fr.ne').mpr
  apply mul_left_cancel₀ dr.ne'
  linear_combination (norm:=ring) -(scale:ℝ)*eq - (pEval P data x y z)*e

theorem charge {D : T20.Spoke.Data} {P : Params} {scale X Y Z μ W : ℕ} {u v w : ℝ}
    {a b : Bern.Span} {off : ℤ} {den : ℕ} (hd : 0<den) (fits : Fits D)
    (wa : 0<Bern.width a) (wb : 0<Bern.width b)
    (x : a.contains (10*u)) (y : a.contains (10*v)) (z : b.contains (10*w))
    (cc : Bern.SpokeCone.ConeOK P Y scale a a b)
    (data : Bern.Spoke.BoxAngle P scale X Y Z μ)
    (extra : Fraction) (nonneg : 0 ≤ val (a.coord (10*u)) (a.coord (10*v)) (b.coord (10*w)) extra)
    (poly : bind P X scale W (expr D 2 0 0 a a b off den - extra)=true)
    (cos : -(pEval P Z (a.coord (10*u)) (a.coord (10*v)) (b.coord (10*w))) / scale =
       GeometryC11Majorant.angleUpper u v w)
    (hu : Interval 0.2736 0.778 u) (hv : Interval 0.2736 0.778 v)
    (hw : Interval (-1) 0.778 w) (feas : Feasible u v w) :
    (off:ℝ)/den - (μ:ℝ)/2^48 * CaseGeometry.angle w u v ≤ D.slack 2 0 0 u v w := by
  have U := (Bern.Span.param wa x).1
  have V := (Bern.Span.param wa y).1
  have W := (Bern.Span.param wb z).1
  have gd := Bern.SpokeCone.negDet_le cc.1 cc.2.2.2.2 (x:=a.coord (10*u)) (y:=a.coord (10*v)) (z:=b.coord (10*w))
    (by rw [Bern.SpokeCone.param wa x,Bern.SpokeCone.param wa y,Bern.SpokeCone.param wb z]
        unfold Bern.det;unfold Feasible at feas;linarith only [feas])
  have pay := data _ _ _ U.1 U.2 V.1 V.2 W.1 W.2 gd _ _ _ hu hv hw feas cos
  rw [bind_eq poly,sub_val,expr_val _ _ _ _ fits _ _ _ _ _ _ _ _ hd,Bern.SpokeCone.param wa x,
    Bern.SpokeCone.param wa y,Bern.SpokeCone.param wb z] at pay
  linarith only [pay,nonneg]
#print axioms bind_eq
#print axioms charge
end
end T20.Spoke.Render
