import T20.NumericPairDeriv
import T20.NumericChord
import T20.NumericHessian

namespace T20.Numeric
open Finset
open scoped BigOperators

def unordered (f : Fin 20 → Fin 20 → ℝ) : ℝ := ∑ i, ∑ j, if i<j then f i j else 0

private theorem foldAccum (n : ℕ) (f : Value → ℕ → Value) (w : ℕ → ℝ)
    (hw : ∀ a k, (f a k).real = a.real + w k) (a : Value) :
    ((List.range n).foldl f a).real = a.real + ∑ k ∈ range n, w k := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,hw,ih,sum_range_succ,add_assoc]

theorem realPairSum (f : ℕ → ℕ → Value) :
    (pairSum f).real = unordered (fun i j => (f i.val j.val).real) := by
  unfold pairSum
  rw [foldAccum _ _ (fun i => ∑ k ∈ range (19-i), (f i (i+k+1)).real) (fun a k => foldReal _ _ a)]
  change (↑(0:ℕ):ℝ) + _ = _
  rw [Nat.cast_zero,zero_add]
  exact orderedSum (fun i j => (f i j).real)

private theorem gate {a : Fin 3} (g : ℝ) (v : Fin 3 → ℝ) :
    (∑ k : Fin 3, (if a=k then g else 0)*v k) = g*v a := by
  simp [ite_mul]

private theorem iteReal (c : Prop) [Decidable c] (x y : Value) : (if c then x else y).real =
    if c then x.real else y.real := by split <;> rfl
private theorem zreal : (Value.nat 0).real=0 := Nat.cast_zero
private theorem areal (x y : Value) : (x.add y).real=x.real+y.real := rfl
private theorem mreal (x y : Value) : (x.mul y).real=x.real*y.real := rfl

theorem dt_direction (p : Fin 3 → Value) (i j : Fin 20) (v : Fin 3 → ℝ) :
    ∑ k : Fin 3, (dt p i.val j.val k.val).real*v k = lineDt p v i j := by
  simp only [dt,areal,iteReal,zreal,Fin.val_inj,add_mul,sum_add_distrib,gate,lineDt]

private theorem twoGates (a b : Fin 3) (z : ℝ) (v : Fin 3 → ℝ) :
    (∑ k : Fin 3, ∑ l : Fin 3, v k*(if a=k ∧ b=l then z else 0)*v l) = v a*z*v b := by
  simp [mul_ite,ite_mul,ite_and,sum_ite_irrel]

theorem ddt_direction (p : Fin 3 → Value) (i j : Fin 20) (v : Fin 3 → ℝ) :
    ∑ k : Fin 3, ∑ l : Fin 3, v k*(ddt p i j k.val l.val).real*v l = lineDdt p v i j := by
  simp only [ddt,areal,iteReal,zreal,Fin.val_inj,mul_add,add_mul,sum_add_distrib,twoGates,lineDdt]
  ring

private theorem unordered_sum {n : ℕ} (f : Fin 20 → Fin 20 → Fin n → ℝ) :
    unordered (fun i j => ∑ k, f i j k) = ∑ k, unordered (fun i j => f i j k) := by
  have eqn (i j : Fin 20) : (if i<j then ∑ k, f i j k else 0) = (∑ k, if i<j then f i j k else 0) := by
    by_cases h : i<j <;> simp [h]
  unfold unordered
  simp only [eqn]
  calc
    _ = ∑ i, ∑ k, ∑ j, if i<j then f i j k else 0 := sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_comm

private theorem unordered_scale (c : ℝ) (f : Fin 20 → Fin 20 → ℝ) :
    unordered (fun i j => f i j*c) = unordered f*c := by
  unfold unordered
  simp only [sum_mul,ite_mul,zero_mul]

theorem directional_gradient (p : Fin 3 → Value) (v : Fin 3 → ℝ) :
    unordered (lineFirst p v) = ∑ k : Fin 3, (grad p k.val).real*v k := by
  simp only [grad,realPairSum,←unordered_scale,mreal]
  rw [← unordered_sum]
  apply congrArg unordered
  funext i j
  unfold lineFirst
  rw [←dt_direction]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  ring

private noncomputable def termH (p : Fin 3 → Value) (i j : Fin 20) (k l : Fin 3) : ℝ :=
  3*(charge p i j).real^5*(dt p i j k).real*(dt p i j l).real+(charge p i j).real^3*(ddt p i j k l).real

private theorem hess_as_sum (p : Fin 3 → Value) (k l : Fin 3) : realHessian p k l =
    unordered (fun i j => termH p i j k l) := by
  simp only [realHessian,hess,realPairSum]
  apply congrArg unordered
  funext i j
  simp only [termH, areal, mreal]
  change (3:ℝ) * _ * _ * _ + _*_ = _
  ring

private theorem unordered_left (c : ℝ) (f : Fin 20 → Fin 20 → ℝ) :
    unordered (fun i j => c*f i j) = c*unordered f := by
  simpa only [mul_comm c] using unordered_scale c f

theorem directional_hessian (p : Fin 3 → Value) (v : Fin 3 → ℝ) :
    unordered (lineSecond p v) = ∑ k : Fin 3, ∑ l : Fin 3, v k * realHessian p k l * v l := by
  have pointwise (i j : Fin 20) : lineSecond p v i j =
      ∑ k : Fin 3, ∑ l : Fin 3, v k * termH p i j k l * v l := by
    rw [lineSecond,← dt_direction,← ddt_direction]
    simp only [termH,sq,Finset.mul_sum,Finset.sum_mul,mul_add,add_mul,Finset.sum_add_distrib]
    congr 1 <;> apply sum_congr rfl <;> intro k _ <;> apply sum_congr rfl <;> intro l _ <;> ring
  calc
    _ = unordered (fun i j => ∑ k : Fin 3, ∑ l : Fin 3, v k * termH p i j k l * v l) :=
      congrArg unordered (funext fun i => funext fun j => pointwise i j)
    _ = _ := by simp only [unordered_sum,unordered_scale,unordered_left,hess_as_sum]
end T20.Numeric
