import T20.NumericProducts
import CAP.PSD.Dominant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
namespace T20.Numeric
private def vc (t : V3) (i : Fin 3) := if i=0 then t.1 else if i=1 then t.2.1 else t.2.2
noncomputable def moment (X : ℕ → V3) (i j : Fin 3) : Value :=
  (List.range 20).foldl (fun s k => s.add ((vc (X k) i).mul (vc (X k) j))) (Value.nat 0)
/-- Strict off-diagonal caps in units of 10⁻⁴, in each frame's own coordinates. -/
def offCap (ref : Bool) (i j : Fin 3) : ℕ :=
  if i=j then 0 else if !ref then 1 else if min i j = 0 then (if max i j = 1 then 55 else 114) else 41
def rowFloor (ref : Bool) (i : Fin 3) : ℕ := 66400 + ∑ j, offCap ref i j
noncomputable def covCheck (r : Bool) (i j : Fin 3) : Bool :=
  let t := moment (if r then referencePoint else rows nominal) i j
  if i=j then (Value.rat (rowFloor r i) 10000).ltTest t else
    let b := Value.rat (offCap r i j) 10000
    ((Value.nat 0).sub b).ltTest t && t.ltTest b

theorem covChecks (r : Bool) (i j : Fin 3) : covCheck r i j = true := by
  cases r <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem covariancePD (ref : Bool) (M : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, M i j=M j i)
    (hd : ∀ i, (rowFloor ref i : ℝ)/10000 < M i i)
    (ho : ∀ i j, i ≠ j → |M i j| ≤ (offCap ref i j : ℝ)/10000) :
    Matrix.PosDef (fun i j : Fin 3 => M i j - if i=j then (6.64:ℝ) else 0) := by
  apply CAP.PSD.posDef_of_dominant
  · intro i j
    by_cases he : i=j
    · subst j; rfl
    · simp [he,Ne.symm he,hs i j]
  · intro i
    have hup : (∑ j : Fin 3, if j=i then 0 else |M i j-(if i=j then (6.64:ℝ) else 0)|) ≤ ∑ j : Fin 3, (offCap ref i j : ℝ)/10000 :=
      Finset.sum_le_sum fun j _ => by
        by_cases h : j=i
        · subst j; simp [offCap]
        · simpa only [if_neg h, if_neg (Ne.symm h), sub_zero] using ho i j (Ne.symm h)
    change (∑ j : Fin 3, if j=i then 0 else |M i j-(if i=j then (6.64:ℝ) else 0)|) < M i i - (if i=i then 6.64 else 0)
    rw [if_pos rfl]
    have hdiag := hd i
    unfold rowFloor at hdiag
    push_cast at hdiag
    rw [← Finset.sum_div] at hup
    linarith only [hup,hdiag]
#print axioms covChecks
end T20.Numeric
