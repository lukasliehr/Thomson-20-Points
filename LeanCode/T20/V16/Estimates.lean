import T20.HullRealization
import T20.HullSphereVerified
import T20.V16.Prepared0
import T20.V16.Prepared1
import T20.V16.CountBind
import T20.GeometryValTotals
import T20.GeometryDegreeEvents
import Mathlib.Data.List.OfFn

namespace T20.V16
open T20.Inner T20.Separation Rank
noncomputable section

open CaseGeometry
def flag (Y : Config) (F : Faceted Y) (i j : I) := adjacent F.mask i j
def tag (Y : Config) (F : Faceted Y) (i j : I) : Side := ⟨flag Y F i j,gram Y i j⟩
def Cap (Y : Config) (F : Faceted Y) := ∀ i j : I,i≠j → (tag Y F i j).allowed
theorem flag_diag (Y : Config) (F : Faceted Y) (i : I) : flag Y F i i=false := F.mask_loop i
theorem flag_swap (Y : Config) (F : Faceted Y) (i j : I) : flag Y F i j=flag Y F j i := F.mask_sym i j
theorem tag_swap (Y : Config) (F : Faceted Y) (i j : I) : tag Y F i j=tag Y F j i :=
  congrArg₂ Side.mk (flag_swap ..) (real_inner_comm ..)
theorem allowed {Y : Config} {F : Faceted Y} (ha : admissible Y) (cap : Cap Y F) {i j : I} (h : i≠j) :
    (tag Y F i j).allowed := cap i j h
theorem cap_of_domains {Y : Config} (F : Faceted Y) (ha : admissible Y)
    (h : Pair.Geometry.StrongDomains F.mask Y) : Cap Y F := by
  intro i j ij
  cases t : flag Y F i j
  · have no : ¬ Pair.PackedEdge F.mask i j := Bool.eq_false_iff.mp t
    have a : gram Y i j≤89/200 := h.nonedge i j ij no
    norm_num [tag,t,Side.allowed,span,V16.Span.contains]
    constructor <;> linarith only [a,gram_neg_one ha i j]
  · have a : gram Y i j≤389/500 := h.cap i j ij
    have b : 5921/20000≤gram Y i j := h.edge i j t
    norm_num [tag,t,Side.allowed,span,V16.Span.contains]
    constructor <;> linarith only [a,b]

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
    |Curves.seriesR cs t| ≤ ((cs.map Int.natAbs).sum : ℕ) :=
  have hb (i : Fin cs.length) : |((cs.getD i.val 0 : ℤ) : ℝ) * CAP.Wsos.tV t i.val| ≤
      ((cs.getD i.val 0).natAbs : ℝ) :=
    (abs_mul _ _).le.trans
      ((mul_le_mul_of_nonneg_left (CAP.Wsos.abs_tV_le ht _) (abs_nonneg _)).trans
        (by simp))
  have h : |Curves.seriesR cs t| ≤ ∑ i : Fin cs.length, ((cs.getD i.val 0).natAbs : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i)
  by simpa only [sum_mapD cs 0 Int.natAbs, Nat.cast_sum] using h

theorem Data.Prepared.coeff {D : Data} (p : D.Prepared) {x : Side} (h : x.allowed) :
    |(D.rad x.e).linear x.t| ≤ D.bound x.e := by
  have hx : |(D.rad x.e).arg x.t|≤1 := by
    rw [Code.correct_arg x _ (p.chart x.e).1]
    cases e : x.e <;> norm_num [Side.normArg,e,Side.allowed,span,V16.Span.contains,abs_le] at h ⊢ <;>
      constructor <;> linarith only [h.1,h.2]
  simpa only [Curve.linear,abs_div,abs_of_pos (show 0 < (2:ℝ)^((D.rad x.e).prec+1) by positivity),
    Data.bound] using div_le_div_of_nonneg_right
      (series_bound (D.rad x.e).force hx) (show 0 ≤ (2:ℝ)^((D.rad x.e).prec+1) by positivity)

#print axioms preparedH
#print axioms Data.Prepared.coeff
end
end T20.V16
