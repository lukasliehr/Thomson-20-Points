import CAP.Core.Kronecker
import CAP.Schema.ThreePoint.Bounds
import CAP.Subdivision.BernSound
import Mathlib.Tactic.FinCases

/-!
An expression and its packed table are compared by Kronecker substitution.
The degree check addresses each variable separately. The sum of the two
unsigned evaluations at (1,1,1) bounds every coefficient before cancellation.
-/
open CAP CAP.Bernstein Finset MvPolynomial
noncomputable section
namespace T20.Separation.Poly

abbrev Polynomial3 := MvPolynomial (Fin 3) ℕ

inductive Expr where
  | lit (k : ℕ)
  | var (i : Fin 3)
  | neg (v : Expr)
  | plus (v w : Expr)
  | times (v w : Expr)

namespace Expr

instance : Neg Expr := ⟨Expr.neg⟩
instance : Add Expr := ⟨Expr.plus⟩
instance : Mul Expr := ⟨Expr.times⟩
instance : Sub Expr := ⟨fun e f => e + -f⟩
instance (n : ℕ) : OfNat Expr n := ⟨Expr.lit n⟩

def power (x : Expr) : ℕ → Expr
  | 0 => 1
  | n+1 => x * power x n

instance : Pow Expr ℕ := ⟨power⟩

def deg (i : Fin 3) : Expr → ℕ
  | .lit _ => 0
  | .var j => if i = j then 1 else 0
  | .neg v => deg i v
  | .plus v w => max (deg i v) (deg i w)
  | .times v w => deg i v + deg i w

def unsigned {R : Type} [CommSemiring R] (g : Fin 3 → R) : Expr → R × R
  | .lit k => (k,0)
  | .var i => (g i,0)
  | .neg v => (unsigned g v).swap
  | .plus v w => unsigned g v + unsigned g w
  | .times v w =>
      let a := unsigned g v
      let b := unsigned g w
      (a.1*b.1 + a.2*b.2, a.1*b.2 + a.2*b.1)

def polys := unsigned (X : Fin 3 → Polynomial3)

def value (v : Expr) (x y t : ℝ) : ℝ :=
  let a := unsigned ![x,y,t] v
  a.1-a.2

theorem map_unsigned {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (g : Fin 3 → R) (v : Expr) :
    unsigned (f ∘ g) v = (f (unsigned g v).1, f (unsigned g v).2) := by
  induction v <;> simp [unsigned, *]

theorem eval_polys {R : Type} [CommSemiring R] (g : Fin 3 → R) (v : Expr) :
    unsigned g v = (eval₂ (Nat.castRingHom R) g v.polys.1, eval₂ (Nat.castRingHom R) g v.polys.2) := by
  have h := map_unsigned (eval₂Hom (Nat.castRingHom R) g) X v
  rw [show (⇑(eval₂Hom (Nat.castRingHom R) g) ∘ X) = g from
    funext fun i => eval₂_X _ _ i] at h
  exact h

theorem v_lit (n : ℕ) (x y t : ℝ) : (Expr.lit n).value x y t = n := by
  simp [value, unsigned]
theorem v_var (i : Fin 3) (x y t : ℝ) : (Expr.var i).value x y t = ![x,y,t] i := by
  simp [value, unsigned]
theorem v_neg (a : Expr) (x y t : ℝ) : (-a).value x y t = -a.value x y t := by
  change (Expr.neg a).value x y t = _
  simp only [value, unsigned, Prod.fst_swap, Prod.snd_swap]
  ring
theorem v_add (a b : Expr) (x y t : ℝ) : (a+b).value x y t = a.value x y t + b.value x y t := by
  change (Expr.plus a b).value x y t = _
  simp only [value, unsigned, Prod.fst_add, Prod.snd_add]
  ring
theorem v_mul (a b : Expr) (x y t : ℝ) : (a*b).value x y t = a.value x y t * b.value x y t := by
  change (Expr.times a b).value x y t = _
  simp only [value, unsigned]
  ring

theorem deg_bound (i : Fin 3) (v : Expr) :
    degreeOf i (polys v).1 ≤ deg i v ∧ degreeOf i (polys v).2 ≤ deg i v := by
  induction v with
  | lit k => simp only [polys, unsigned, deg, show (k : Polynomial3) = C k from (map_natCast (C : ℕ →+* Polynomial3) k).symm, degreeOf_C, degreeOf_zero, le_rfl, and_self]
  | var j => simp [polys,unsigned, deg, degreeOf_X]
  | neg v ih => exact ⟨ih.2,ih.1⟩
  | plus v w hv hw =>
    exact ⟨(degreeOf_add_le _ _ _).trans (max_le_max hv.1 hw.1),
      (degreeOf_add_le _ _ _).trans (max_le_max hv.2 hw.2)⟩
  | times v w hv hw =>
    exact ⟨(degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add hv.1 hw.1))
      ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add hv.2 hw.2))),
      (degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add hv.1 hw.2))
      ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add hv.2 hw.1)))⟩


theorem value_pow (e : Expr) (x y t : ℝ) (n : ℕ) :
    (e^n).value x y t = e.value x y t ^ n := by
  change (power e n).value x y t = _
  induction n with
  | zero => exact (v_lit 1 x y t).trans (by rw [Nat.cast_one,pow_zero])
  | succ n ih => rw [power, v_mul, ih, pow_succ']

theorem all_coeffs (F : Polynomial3) (q : ℕ) (hF : ∀ m ∈ F.support, ∀ i, m i < q)
    (g : (Fin 3 →₀ ℕ) → ℝ) (hz : ∀ m, coeff m F = 0 → g m = 0) :
    ∑ m ∈ F.support, g m = ∑ u ∈ range (q*(q*q)), g (unpos q u) := by
  rw [← Finset.sum_filter_of_ne (p := fun p => unpos q p ∈ F.support)
    (fun p _ hp => mem_support_iff.mpr fun h0 => hp (hz _ h0))]
  refine Finset.sum_nbij' (pos q) (unpos q) ?_ ?_ ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr
      ⟨mem_range.mpr (pos_lt (hF m hm)), by rwa [unpos_pos (hF m hm)]⟩
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun m hm => unpos_pos (hF m hm)
  · exact fun p _ => pos_unpos q p
  · exact fun m hm => congrArg g (unpos_pos (hF m hm)).symm

theorem real_eval (F : Polynomial3) (q : ℕ) (hF : ∀ m ∈ F.support, ∀ i, m i < q)
    (x y t : ℝ) :
    eval₂ (Nat.castRingHom ℝ) ![x,y,t] F =
      ∑ k ∈ range q, ∑ j ∈ range q, ∑ i ∈ range q,
      (↑(coeff (expo i j k) F : ℕ) : ℝ)*x^i*y^j*t^k := by
  rw [eval₂_eq']
  rw [all_coeffs F q hF _ (fun m h => by simp [h]), sum_range_mul' q, sum_range_mul' q]
  exact sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi =>
    by simp [unpos_digits (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk),
      Fin.prod_univ_three, mul_assoc]

theorem eval_nat (v : Expr) (g : Fin 3 → ℕ) :
    unsigned g v = (eval g v.polys.1, eval g v.polys.2) := by
  have h := map_unsigned (eval g) X v
  simpa only [polys,Function.comp_def,eval_X] using h

theorem coeff_cap (v : Expr) (m : Fin 3 →₀ ℕ) :
    coeff m v.polys.1 + coeff m v.polys.2 ≤
      (unsigned (fun _ => (1:ℕ)) v).1 + (unsigned (fun _ => (1:ℕ)) v).2 := by
  rw [eval_nat]
  exact Nat.add_le_add (CAP.ThreePoint.coeff_le_csum _ m) (CAP.ThreePoint.coeff_le_csum _ m)

theorem degree1 (v : Expr) {q : ℕ} (h : ∀ i, deg i v < q) :
    ∀ m ∈ v.polys.1.support, ∀ i, m i < q :=
  fun _ hm i => (le_degreeOf_of_mem_support i hm).trans_lt
    ((deg_bound i v).1.trans_lt (h i))

theorem degree2 (v : Expr) {q : ℕ} (h : ∀ i, deg i v < q) :
    ∀ m ∈ v.polys.2.support, ∀ i, m i < q :=
  fun _ hm i => (le_degreeOf_of_mem_support i hm).trans_lt
    ((deg_bound i v).2.trans_lt (h i))
end Expr
end T20.Separation.Poly
