import T20.NumericDeriv
import T20.NumericRoot
import Mathlib.Tactic.FinCases

namespace T20.Numeric


noncomputable def coef (i c : ℕ) : ℝ × ℝ × ℝ :=
  let (k,j,s) := rowSpec i
  let e : ℝ := if s then 1 else -1
  let cc : ℝ := if j=0 then 1 else -1/2
  let ss : ℝ := if j=0 then 0 else if j=1 then Real.sqrt 3/2 else -Real.sqrt 3/2
  let off : ℝ := if k=3 ∧ c=2 then e else 0
  let lin : ℝ := if k=3 then 0 else if k<2 then (if c=2 then e else 0) else
    (if c=0 then cc else if c=1 then ss else 0)
  let rad : ℝ := if k=0 then (if c=0 then cc/2-ss*(Real.sqrt 3/2) else if c=1 then ss/2+cc*(Real.sqrt 3/2) else 0)
    else if k=1 then (if c=0 then cc else if c=1 then ss else 0)
    else if k=2 then (if c=0 then -ss*e else if c=1 then cc*e else 0) else 0
  (off,lin,rad)

def vcoord (v : V3) (c : Fin 3) : ℝ := if c=0 then v.1.real else if c=1 then v.2.1.real else v.2.2.real

private theorem va (x y : Value) : (x.add y).real=x.real+y.real := rfl
private theorem vs (x y : Value) : (x.sub y).real=x.real-y.real := rfl
private theorem vm (x y : Value) : (x.mul y).real=x.real*y.real := rfl
private theorem vi (x : Value) : x.inv.real=x.real⁻¹ := rfl
private theorem vr (x : Value) : x.sqrt.real=Real.sqrt x.real := rfl
private theorem vn (a : ℕ) : (Value.nat a).real=(a:ℝ) := rfl
private theorem vq (a d : ℕ) : (Value.rat a d).real=(a:ℝ)/d := rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
theorem rowJet (p : Fin 3 → Value) (i : Fin 20) (c : Fin 3) :
    let b := coef i.val c.val
    let x := (p (active i.val)).real
    vcoord (rows p i.val) c = b.1+b.2.1*x+b.2.2*circleRadius x ∧
    vcoord (drow p i.val false) c = b.2.1+b.2.2*(-x/circleRadius x) ∧
    vcoord (drow p i.val true) c = b.2.2*(-(circleRadius x)⁻¹^3) := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  fin_cases i <;> fin_cases c <;>
    norm_num [h20,h21,h10,vcoord,rows,drow,rot,coef,active,rowSpec,spec,circleRadius,va,vs,vm,vi,vr,vn,vq,sq,div_eq_mul_inv] <;>
    repeat' apply And.intro <;> try ring
  all_goals try simp only [← inv_pow]
  all_goals try ring
  all_goals try simp
  all_goals done

theorem rowDerivAlong (P : ℝ → Fin 3 → Value) (i : Fin 20) (c : Fin 3) (t v : ℝ)
    (hg : HasDerivAt (fun s => (P s (active i.val)).real) v t)
    (h : 0 < 1-(P t (active i.val)).real^2) :
    HasDerivAt (fun s => vcoord (rows (P s) i.val) c)
      (vcoord (drow (P t) i.val false) c*v) t := by
  let b := coef i.val c.val
  have he : (fun s => vcoord (rows (P s) i.val) c) = fun s => b.1+b.2.1*(P s (active i.val)).real+
      b.2.2*circleRadius (P s (active i.val)).real := funext fun s => (rowJet (P s) i c).1
  rw [he,(rowJet (P t) i c).2.1]
  exact affineRadialFirst _ _ _ hg h

theorem rowSecondAlong (P : ℝ → Fin 3 → Value) (i : Fin 20) (c : Fin 3) (t v : ℝ)
    (hg : HasDerivAt (fun s => (P s (active i.val)).real) v t)
    (h : 0 < 1-(P t (active i.val)).real^2) :
    HasDerivAt (fun s => vcoord (drow (P s) i.val false) c)
      (vcoord (drow (P t) i.val true) c*v) t := by
  let b := coef i.val c.val
  have he : (fun s => vcoord (drow (P s) i.val false) c) = fun s => b.2.1+
      b.2.2*(-(P s (active i.val)).real/circleRadius (P s (active i.val)).real) := funext fun s => (rowJet (P s) i c).2.1
  rw [he,(rowJet (P t) i c).2.2]
  exact affineRadialSecond _ _ hg h
#print axioms rowSecondAlong
end T20.Numeric
