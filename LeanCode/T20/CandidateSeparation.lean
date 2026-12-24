import T20.Candidate
import T20.NumericModel
import T20.NumericRoot

namespace T20

private theorem boxNumeric {p : Fin 3 → ℝ} (hp : CandidateBox p) (i : Fin 3) :
    (Numeric.lowerMilli i : ℝ)/1000 ≤ p i ∧ p i ≤ ((Numeric.lowerMilli i+1:ℕ):ℝ)/1000 := by
  fin_cases i
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2

namespace Numeric
noncomputable def widePoint (p : Fin 3 → ℝ) (hp : CandidateBox p) (i : Fin 3) :=
  wideValue i (p i) (boxNumeric hp i).1 (boxNumeric hp i).2

private noncomputable def distinctCheck (i j : ℕ) :=
  decide (i = j) || (gram (rows wideNominal i) (rows wideNominal j)).ltTest (Value.nat 1)

set_option maxRecDepth 60000 in
theorem distinctChecks : (List.range 20).all (fun i => (List.range 20).all (distinctCheck i)) = true := by decide +kernel

theorem wide_dot_lt_one {p : Fin 3 → ℝ} (hp : CandidateBox p) {i j : Fin 20} (h : i ≠ j) :
    inner ℝ (conf p i) (conf p j) < 1 := by
  let w := widePoint p hp
  have hball (a : Fin 3) : (w a).ball = (wideNominal a).ball := rfl
  have hb := gramBall (rowsBall hball i.val) (rowsBall hball j.val)
  have hrow := List.all_eq_true.mp distinctChecks i.val (List.mem_range.mpr i.isLt)
  have hpair := List.all_eq_true.mp hrow j.val (List.mem_range.mpr j.isLt)
  have hne : i.val ≠ j.val := fun h' => h (Fin.ext h')
  simp only [distinctCheck, decide_eq_false hne, Bool.false_or] at hpair
  have ht : (gram (rows w i.val) (rows w j.val)).ltTest (Value.nat 1) = true := by
    simpa only [Value.ltTest,Value.sub,hb] using hpair
  have hr := Value.lt_of_test _ _ ht
  rw [realGram, numericRows_eq_conf, numericRows_eq_conf] at hr
  have hw (k) : (w k).real = p k := rfl
  have h1 : (Value.nat 1).real = 1 := Nat.cast_one
  simpa only [hw, h1] using hr
end Numeric

theorem conf_injective (p : Fin 3 → ℝ) (hp : CandidateBox p) : Function.Injective (conf p) := by
  intro i j hij
  by_contra hne
  have h := Numeric.wide_dot_lt_one hp hne
  rw [hij, real_inner_self_eq_norm_sq, conf_norm p hp j] at h
  norm_num at h

theorem conf_admissible (p : Fin 3 → ℝ) (hp : CandidateBox p) : admissible (conf p) :=
  ⟨conf_injective p hp, conf_norm p hp⟩

#print axioms conf_admissible
end T20
