import T20.Chamber.FinalBox
import T20.Chamber.Flow0
import T20.Chamber.Flow1
namespace T20.Chamber
open CaseGeometry TerminalDomain
noncomputable section

theorem flows (r : Row) (n : Nat) (hn : n<count r) : rowOK r n=true := by
  fin_cases r
  · exact flow0 n hn
  · exact flow1 n hn

def Bound (r : Row) : ℝ := if r=0 then 150.881602558688757091 else 150.881675011624216669
def RestrictedBox (r : Row) (Y : Config) := ∀ p : PairId, raw Y p ∈ Set.Icc ((gbox r p).1:ℝ) ((gbox r p).2:ℝ)
def LastComparison (r : Row) := ∀ Y : Config, Eligible r Y → RestrictedBox r Y → Bound r ≤ energy Y

theorem enter_restricted (r : Row) (cuts : CutComparisons r) {Y : Config} (hy : Eligible r Y) :
    RestrictedBox r Y := final_bounds r Y hy.2.2.1 (propagate r (flows r) cuts _ le_rfl _ hy)

theorem excluded (r : Row) (cuts : CutComparisons r) (last : LastComparison r) {Y : Config}
    (hy : admissible Y) (hs : stationary Y) (h : Hull (matrix r) Y) (hu : lowEnergy Y) : False := by
  have el : Eligible r Y := ⟨hy,hs,h,hu⟩
  have lower := last Y el (enter_restricted r cuts el)
  have lt : (150.881568334:ℝ)<Bound r := by fin_cases r <;> norm_num [Bound]
  exact (not_lt_of_ge (hu : energy Y ≤ 150.881568334)) (lt.trans_le lower)

#print axioms enter_restricted
#print axioms excluded
end
end T20.Chamber
