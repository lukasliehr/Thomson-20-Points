import T20.Contact.Prepared0
import T20.Contact.Prepared1
import T20.Contact.CountBind
import T20.GeometryValTotals
import T20.GeometryDegreeEvents
import Mathlib.Data.List.OfFn

namespace T20.Counts
open T20.Inner T20.Separation Rank Curves
noncomputable section

def flag (Y : Config) (i j : I) := decide (j ∈ DegreeEvents.neighbors Y i 0.425)
def tag (Y : Config) (i j : I) : Side := ⟨flag Y i j,gram Y i j⟩
def Cap (Y : Config) : Prop := ∀ i j, i ≠ j → gram Y i j ≤ 0.778
theorem flag_iff (Y : Config) (i j : I) :
    flag Y i j=true ↔ i≠j ∧ 0.425≤gram Y i j := by
  simp [flag,DegreeEvents.neighbors,DegreeEvents.available,ne_comm]
theorem flag_diag (Y : Config) (i : I) : flag Y i i=false :=
  Bool.eq_false_iff.mpr fun h => ((flag_iff Y i i).mp h).1 rfl
theorem flag_swap (Y : Config) (i j : I) : flag Y i j=flag Y j i := by
  apply Bool.eq_iff_iff.mpr
  rw [flag_iff,flag_iff,ne_comm,gram_symm Y i j]
theorem tag_swap (Y : Config) (i j : I) : tag Y i j=tag Y j i :=
  congrArg₂ Side.mk (flag_swap ..) (real_inner_comm ..)

theorem allowed {Y : Config} (ha : admissible Y) (cap : Cap Y) {i j : I} (h : i≠j) :
    (tag Y i j).allowed := by
  cases t : flag Y i j
  · have u : gram Y i j < 0.425 := lt_of_not_ge (fun hi => Bool.noConfusion (t.symm.trans ((flag_iff ..).mpr ⟨h,hi⟩)))
    norm_num [tag,t,Side.allowed,span,Bern.Span.contains]
    constructor <;> linarith only [gram_neg_one ha i j,u]
  · have p := ((flag_iff ..).mp t).2
    norm_num [tag,t,Side.allowed,span,Bern.Span.contains]
    constructor <;> linarith only [p,cap i j h]

structure Data.Prepared (D : Data) : Prop where
  chart : Code.ChartOK D
  approx : ∀ {x : Side}, x.allowed → (D.rad x.e).approx x.t - (D.rad x.e).loss ≤
      (1+(1+x.t)*(D.rad x.e).linear x.t) * (Real.sqrt (2-2*x.t))⁻¹
  deriv : ∀ {x : Side}, x.allowed → |(D.inv x.e).approx x.t - (Real.sqrt (2-2*x.t))⁻¹^3| ≤ (D.inv x.e).loss

theorem preparedH : dataH.Prepared where
  chart := Code.chartH
  approx := by
    rintro ⟨_ | _,t⟩ h
    · exact (Radial0.prices (t:=t) h).1
    · exact (Radial1.prices (t:=t) h).1
  deriv := by
    rintro ⟨_ | _,t⟩ h
    · exact (Radial0.prices (t:=t) h).2
    · exact (Radial1.prices (t:=t) h).2

theorem sum_mapD {α : Type} (l : List α) (z : α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.getD i.val z) := by
  simp (disch := exact Fin.isLt _) only [← List.sum_ofFn,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,
    Option.getD_some,List.ofFn_getElem_eq_map]

theorem series_bound (cs : List ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    |seriesR cs t| ≤ ((cs.map Int.natAbs).sum : ℕ) :=
  have hb (i : Fin cs.length) : |((cs.getD i.val 0 : ℤ) : ℝ) * CAP.Wsos.tV t i.val| ≤
      ((cs.getD i.val 0).natAbs : ℝ) :=
    (abs_mul _ _).le.trans
      ((mul_le_mul_of_nonneg_left (CAP.Wsos.abs_tV_le ht _) (abs_nonneg _)).trans
        (by simp))
  have h : |seriesR cs t| ≤ ∑ i : Fin cs.length, ((cs.getD i.val 0).natAbs : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i)
  by simpa only [sum_mapD cs 0 Int.natAbs, Nat.cast_sum] using h

theorem Data.Prepared.coeff {D : Data} (p : D.Prepared) {x : Side} (h : x.allowed) :
    |(D.rad x.e).linear x.t| ≤ D.bound x.e := by
  have hx : |(D.rad x.e).arg x.t|≤1 := by
    rw [Code.correct_arg x _ (p.chart x.e).1]
    cases e : x.e <;> norm_num [Side.normArg,e,Side.allowed,span,Bern.Span.contains,abs_le] at h ⊢ <;>
      constructor <;> linarith only [h.1,h.2]
  simpa only [Curve.linear,abs_div,abs_of_pos (show 0 < (2:ℝ)^((D.rad x.e).prec+1) by positivity),
    Data.bound] using div_le_div_of_nonneg_right
      (series_bound (D.rad x.e).force hx) (show 0 ≤ (2:ℝ)^((D.rad x.e).prec+1) by positivity)

#print axioms preparedH
#print axioms Data.Prepared.coeff
end
end T20.Counts
