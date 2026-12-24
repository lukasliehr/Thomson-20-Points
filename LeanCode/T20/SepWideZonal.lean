import T20.SepFormula

open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace T20.Rank.Zonal
open T20.Separation T20.Separation.Poly CAP.Bernstein

abbrev NumericValid (f : Formula) (w : ℕ) : Prop :=
  0 < f.denominator ∧ 0 < f.scale ∧ f.num.sum = (f.denominator:ℤ) ∧
    T20.Separation.Poly.check {f.params with V:=w} 0 0 f.diff = true

theorem wide_identity {f : Formula} {w : ℕ} (h : NumericValid f w) (u v : V) :
    (f.scale:ℝ)*eval ⟪u,v⟫ f.num = atPair (expansion f.modes 0) u v := by
  have hz := check_sound h.2.2.2 (u 0) (v 0) (planar u v)
  simp only [Formula.diff,sub_value,Expr.v_mul,Expr.v_lit,poly_value,Nat.cast_zero,zero_mul,sub_eq_zero] at hz
  simpa only [asPair,at_dot] using! hz

theorem valid_of_original {f : Formula} (h : f.certified=true) : NumericValid f 256 := by
  obtain ⟨hd,hs,he,hc⟩ := Formula.certified.parts h
  exact ⟨by exact_mod_cast hd,by exact_mod_cast hs,he,hc⟩

theorem wide_one {f : Formula} {w : ℕ} (h : NumericValid f w) : f.val 1=1 := by
  rw [Formula.val,eval_one,h.2.2.1,Int.cast_natCast,div_self (by exact_mod_cast h.1.ne')]

theorem phase_any {ι : Type*} (s : Finset ι) (Y : ι → V) (a : ι → ℝ) (m : ℕ) :
    0≤∑ i∈s,∑ j∈s,a i*a j*phase m (Y i) (Y j) := by
  let A i := a i*(spin (Y i 1) (Y i 2) m).1
  let B i := a i*(spin (Y i 1) (Y i 2) m).2
  apply (add_nonneg (sq_nonneg (∑ i∈s,A i)) (sq_nonneg (∑ i∈s,B i))).trans_eq
  simp only [sq,sum_mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold A B phase; ring

theorem expansion_any {ι : Type*} (s : Finset ι) (Y : ι → V) (hy : ∀ i,‖Y i‖=1)
    (a : ι → ℝ) (ms : List Mode) (m : ℕ) :
    0≤∑ i∈s,∑ j∈s,a i*a j*atPair (expansion ms m) (Y i) (Y j) := by
  induction ms generalizing m with
  | nil => simp [expansion,atPair,Expr.v_lit]
  | cons v q ih =>
    have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) v.1)
      (phase_any s Y (fun i => a i*eval ((Y i) 0) v.2) m)
    apply (add_nonneg hp (ih (m+1))).trans_eq
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [expansion,atPair,Expr.v_add,Expr.v_mul,Expr.v_lit,poly_value]
    simp only [asPair,at_X,at_Y,(phases_value (hy i) (hy j) m).1]
    ring

theorem wide_psd {ι : Type*} {f : Formula} {w : ℕ} (h : NumericValid f w)
    (s : Finset ι) (Y : ι → V) (hy : ∀ i,‖Y i‖=1) (a : ι → ℝ) :
    0≤∑ i∈s,∑ j∈s,a i*a j*f.val ⟪Y i,Y j⟫ := by
  have hv := expansion_any s Y hy a f.modes 0
  have hd : 0 < (f.denominator:ℝ) := by exact_mod_cast h.1
  have hs : 0 < (f.scale:ℝ) := by exact_mod_cast h.2.1
  apply (mul_nonneg (mul_nonneg (inv_nonneg.mpr hd.le) (inv_nonneg.mpr hs.le)) hv).trans_eq
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← wide_identity h,Formula.val]
  field_simp

end T20.Rank.Zonal
