import T20.NumericRoot
import T20.NumericEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace T20.Numeric
open Finset
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem ab (x y : Value) : (x.add y).ball=CAP.Interval.fadd offset x.ball y.ball := rfl
private theorem sb (x y : Value) : (x.sub y).ball=CAP.Interval.fsub offset x.ball y.ball := rfl
private theorem mb (x y : Value) : (x.mul y).ball=CAP.Interval.fmul precision offset x.ball y.ball := rfl
private theorem ib (x : Value) : x.inv.ball=CAP.Interval.finv precision offset x.ball := rfl
private theorem rb (x : Value) : x.sqrt.ball=CAP.Interval.fsqrt precision offset x.ball
    (Nat.sqrt ((x.ball.1-offset) <<< precision)) := rfl
private theorem iteB (c : Prop) [Decidable c] (x y : Value) : (if c then x else y).ball =
    (if c then x.ball else y.ball) := by split <;> rfl

private theorem drowBE {p q : Fin 3 → Value} (h : ∀ k, (p k).ball=(q k).ball) (i : ℕ) (ord : Bool) :
    vb (drow p i ord) = vb (drow q i ord) := by
  unfold drow
  generalize spec i = v
  obtain ⟨k,j,s⟩ := v
  by_cases hk0 : k=0 <;> by_cases hk1 : k=1 <;> by_cases hk2 : k=2 <;>
    simp [vb,rot,hk0,hk1,hk2,ab,sb,mb,ib,rb,iteB,h]

private theorem dtBE {p q : Fin 3 → Value} (h : ∀ k, (p k).ball=(q k).ball) (i j k : ℕ) :
    (dt p i j k).ball = (dt q i j k).ball := by
  simp only [dt,ab,iteB,gramBall (drowBE h i false) (rowsBall h j),gramBall (rowsBall h i) (drowBE h j false)]

private theorem ddtBE {p q : Fin 3 → Value} (h : ∀ k, (p k).ball=(q k).ball) (i j k l : ℕ) :
    (ddt p i j k l).ball = (ddt q i j k l).ball := by
  simp only [ddt,ab,iteB,gramBall (drowBE h i true) (rowsBall h j),gramBall (rowsBall h i) (drowBE h j true),
    gramBall (drowBE h i false) (drowBE h j false)]

private theorem foldAgree {β : Type} (proj : Value → β) (ks : List ℕ) (f g : Value → ℕ → Value)
    (hm : ∀ x y, proj x=proj y → ∀ n, proj (f x n)=proj (g y n)) (a b : Value) (hh : proj a=proj b) :
    proj (ks.foldl f a)=proj (ks.foldl g b) := by
  induction ks generalizing a b with
  | nil => exact hh
  | cons j tl ih => exact ih (f a j) (g b j) (hm a b hh j)

theorem pairAgree {β : Type} (proj : Value → β)
    (ha : ∀ x y u v : Value, proj x=proj y → proj u=proj v → proj (x.add u)=proj (y.add v))
    (f g : ℕ → ℕ → Value) (h : ∀ i j, proj (f i j)=proj (g i j)) : proj (pairSum f)=proj (pairSum g) := by
  unfold pairSum
  apply foldAgree
  · intro a b hab i
    apply foldAgree
    · intro u v huv k
      exact ha _ _ _ _ huv (h i (i+k+1))
    · exact hab
  · rfl

private theorem sumBE (f g : ℕ → ℕ → Value) (h : ∀ i j, (f i j).ball=(g i j).ball) :
    (pairSum f).ball=(pairSum g).ball := pairAgree Value.ball
      (fun a b c d hab hcd => congrArg₂ (CAP.Interval.fadd offset) hab hcd) f g h

theorem gradBall {p q : Fin 3 → Value} (h : ∀ k, (p k).ball=(q k).ball) (k : ℕ) :
    (grad p k).ball=(grad q k).ball := by
  apply sumBE
  intro i j
  simp only [mb,chargeBall h i j,dtBE h i j k]

theorem hessBall {p q : Fin 3 → Value} (h : ∀ k, (p k).ball=(q k).ball) (k l : ℕ) :
    (hess p k l).ball=(hess q k l).ball := by
  apply sumBE
  intro i j
  simp only [ab,mb,chargeBall h i j,dtBE h i j k,dtBE h i j l,ddtBE h i j k l]

theorem pivotBall {p q : Fin 3 → Value} (h : ∀ k, (p k).ball=(q k).ball) :
    vb (shiftedPivots p) = vb (shiftedPivots q) := by
  simp only [vb,shiftedPivots,sb,mb,ib,hessBall h]

private theorem ar (x y : Value) : (x.add y).real=x.real+y.real := rfl
private theorem sr (x y : Value) : (x.sub y).real=x.real-y.real := rfl
private theorem mr (x y : Value) : (x.mul y).real=x.real*y.real := rfl
private theorem ir (x : Value) : x.inv.real=x.real⁻¹ := rfl
private theorem nr (x : ℕ) : (Value.nat x).real=(x:ℝ) := rfl
private theorem iteR (c : Prop) [Decidable c] (x y : Value) : (if c then x else y).real=
    (if c then x.real else y.real) := by split <;> rfl

private theorem ddtSymm (p : Fin 3 → Value) (i j k l : ℕ) : (ddt p i j k l).real=(ddt p i j l k).real := by
  by_cases equal : k=l
  · subst l; rfl
  by_cases hik : (active i).val=k <;> by_cases hil : (active i).val=l <;>
    by_cases hjk : (active j).val=k <;> by_cases hjl : (active j).val=l <;>
    simp [ddt,ar,iteR,nr,hik,hil,hjk,hjl,equal,Ne.symm equal] <;> ring

noncomputable def realHessian (p : Fin 3 → Value) (k l : Fin 3) : ℝ := (hess p k.val l.val).real

theorem realHessian_symm (p : Fin 3 → Value) (k l : Fin 3) : realHessian p k l=realHessian p l k := by
  apply pairAgree Value.real (fun a b c d h g => congrArg₂ (fun x y : ℝ => x+y) h g)
  intro i j
  simp only [ar,mr,ddtSymm p i j k.val l.val]
  ring

private theorem positiveOfBE {x y : Value} (h : x.ball=y.ball) (hy : (Value.nat 0).ltTest y=true) : 0<x.real := by
  have hx : (Value.nat 0).ltTest x=true := by simpa only [Value.ltTest,sb,h] using hy
  simpa only [nr,Nat.cast_zero] using Value.lt_of_test _ _ hx

private theorem triplePositive {a b : V3} (hh : vb a = vb b)
    (hc : ((Value.nat 0).ltTest b.1 && (Value.nat 0).ltTest b.2.1 && (Value.nat 0).ltTest b.2.2) = true) :
    0 < a.1.real ∧ 0 < a.2.1.real ∧ 0 < a.2.2.real := by
  have h12 := Bool.and_eq_true_iff.mp hc
  have h1 := Bool.and_eq_true_iff.mp h12.1
  have e1 : a.1.ball = b.1.ball := congrArg Prod.fst hh
  have e2 : a.2.1.ball = b.2.1.ball := congrArg (fun x : Ball × Ball × Ball => x.2.1) hh
  have e3 : a.2.2.ball = b.2.2.ball := congrArg (fun x : Ball × Ball × Ball => x.2.2) hh
  exact ⟨positiveOfBE e1 h1.1,positiveOfBE e2 h1.2,positiveOfBE e3 h12.2⟩

theorem positivePivots (p : Fin 3 → Value) (h : ∀ k, (p k).ball=(wideNominal k).ball) :
    0<(shiftedPivots p).1.real ∧ 0<(shiftedPivots p).2.1.real ∧ 0<(shiftedPivots p).2.2.real :=
  triplePositive (a := shiftedPivots p) (b := shiftedPivots wideNominal) (pivotBall h) pivotChecks

private theorem ldlLower (a b c d e f : ℝ) (ha : 0<a)
    (hD : 0<d-(b/a)*b) (hT : 0<f-(c/a)*c-((e-(c/a)*b)/(d-(b/a)*b))*(e-(c/a)*b))
    (x y z : ℝ) : 0 ≤ a*x^2+2*b*x*y+2*c*x*z+d*y^2+2*e*y*z+f*z^2 := by
  let l := b/a
  let m := c/a
  let D := d-l*b
  let E := e-m*b
  let n := E/D
  let T := f-m*c-n*E
  have hb : b=a*l := by dsimp [l]; field_simp [ha.ne'] <;> ring
  have hc : c=a*m := by dsimp [m]; field_simp [ha.ne'] <;> ring
  have hD' : 0<D := hD
  have hn : E=D*n := by dsimp only [n]; field_simp [hD'.ne'] <;> ring
  have hd : d=a*l^2+D := by change d=a*l^2+(d-l*b); rw [hb]; ring
  have he : e=a*l*m+D*n := by rw [← hn]; change e=a*l*m+(e-m*b); rw [hb]; ring
  have hf : f=a*m^2+D*n^2+T := by change f=a*m^2+D*n^2+(f-m*c-n*E); rw [hc,hn]; ring
  have hT' : 0<T := hT
  calc
    0 ≤ a*(x+l*y+m*z)^2+D*(y+n*z)^2+T*z^2 := by positivity
    _ = _ := by rw [hb,hc,hd,he,hf]; ring

theorem hessianLowerOfBalls (p : Fin 3 → Value) (hp : ∀ k, (p k).ball=(wideNominal k).ball) (v : Fin 3 → ℝ) :
    (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * realHessian p i j * v j := by
  have e0 : (0 : Fin 3).val = 0 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e2 : (2 : Fin 3).val = 2 := rfl
  let H := realHessian p
  have h := positivePivots p hp
  have h1 : 0 < H 0 0 - 1 := by simpa only [H,realHessian,e0,e1,e2,shiftedPivots,sr,nr,Nat.cast_one] using h.1
  have h2 : 0 < (H 1 1-1)-(H 1 0/(H 0 0-1))*H 1 0 := by
    simpa only [H,realHessian,e0,e1,e2,shiftedPivots,sr,mr,ir,nr,Nat.cast_one,div_eq_mul_inv] using h.2.1
  have h3 : 0 < (H 2 2-1)-(H 2 0/(H 0 0-1))*H 2 0-
      (((H 2 1-(H 2 0/(H 0 0-1))*H 1 0)/((H 1 1-1)-(H 1 0/(H 0 0-1))*H 1 0))*(H 2 1-(H 2 0/(H 0 0-1))*H 1 0)) := by
    simpa only [H,realHessian,e0,e1,e2,shiftedPivots,sr,mr,ir,nr,Nat.cast_one,div_eq_mul_inv] using h.2.2
  have hq := ldlLower _ _ _ _ _ _ h1 h2 h3 (v 0) (v 1) (v 2)
  change (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * H i j * v j
  simp only [Fin.sum_univ_three]
  rw [show H 0 1=H 1 0 from realHessian_symm p 0 1,show H 0 2=H 2 0 from realHessian_symm p 0 2,
    show H 1 2=H 2 1 from realHessian_symm p 1 2]
  linarith only [hq]

theorem fullBoxHessian (x : Fin 3 → ℝ) (lo : ∀ i, (lowerMilli i:ℝ)/1000 ≤ x i)
    (hi : ∀ i, x i ≤ ((lowerMilli i+1:ℕ):ℝ)/1000) (v : Fin 3 → ℝ) :
    (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * realHessian (fun k => wideValue k (x k) (lo k) (hi k)) i j * v j :=
  hessianLowerOfBalls (fun k => wideValue k (x k) (lo k) (hi k)) (fun _ => rfl) v
#print axioms fullBoxHessian
end T20.Numeric
