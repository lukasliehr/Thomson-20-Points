import T20.CandidateSmooth
import T20.DirectionalSums

namespace T20.Numeric
open scoped BigOperators Topology
open Filter Set Finset

abbrev Par := Fin 3 → ℝ

/-- The real projection is always the requested point. Inside the parameter box the
ball carries its certified uniform enclosure; outside it only the real projection is used. -/
noncomputable def represented (x : Par) (i : Fin 3) : Value := by
  classical
  exact if h : CandidateBox x then widePoint x h i else
    ⟨(0,0,false),x i,by simp [CAP.Interval.FEnc]⟩

@[simp] theorem represented_real (x : Par) (i : Fin 3) : (represented x i).real = x i := by
  classical
  unfold represented
  split <;> rfl

theorem represented_ball {x : Par} (h : CandidateBox x) (i : Fin 3) :
    (represented x i).ball = (wideNominal i).ball := by
  classical
  simp only [represented,dif_pos h]
  rfl

private theorem interior_component {x : Par} (h : CandidateBox x) (i : Fin 3) :
    -1 < x i ∧ x i < 1 := by
  fin_cases i
  · change -1 < x 0 ∧ x 0 < 1
    constructor <;> linarith [h.1.1,h.1.2]
  · change -1 < x 1 ∧ x 1 < 1
    constructor <;> linarith [h.2.1.1,h.2.1.2]
  · change -1 < x 2 ∧ x 2 < 1
    constructor <;> linarith [h.2.2.1,h.2.2.2]

theorem pathFirstWith (x d : Par) (t : ℝ) (hb : CandidateBox (x+t • d))
    (P : ℝ → Fin 3 → Value) (hreal : ∀ s k, (P s k).real = (x+s • d) k) :
    HasDerivAt (fun s : ℝ => energy (conf (x+s • d))) (unordered (lineFirst (P t) d)) t := by
  let y := fun s : ℝ => x + s • d
  have vary (i : Fin 3) : HasDerivAt (fun s => (P s i).real) (d i) t := by
    simp only [hreal,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (HasDerivAt.fun_add (hasDerivAt_const t (x i)) ((hasDerivAt_id' t).mul_const (d i))).congr_deriv (by simp)
  have hel (i : Fin 3) : 0 < 1-(P t i).real^2 := by
    have h := interior_component hb i
    simp only [hreal]
    change 0 < 1-(y t i)^2
    have h' : -1 < y t i ∧ y t i < 1 := h
    nlinarith [mul_pos (show 0 < 1 - y t i by linarith [h'.2]) (show 0 < 1+y t i by linarith [h'.1])]
  have hsep (i j : Fin 20) (hij : i < j) : 0 < 2-2*(gram (rows (P t) i) (rows (P t) j)).real := by
    rw [realGram, numericRows_eq_conf, numericRows_eq_conf]
    simp only [hreal]
    linarith [wide_dot_lt_one hb hij.ne]
  have hd : HasDerivAt (fun s => unordered (fun i j => (charge (P s) i j).real))
      (unordered (lineFirst (P t) d)) t := by
    unfold unordered
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    by_cases h : i<j
    · simp only [if_pos h]
      exact chargeFirst P d t vary hel i j (hsep i j h)
    · simp only [if_neg h]
      exact hasDerivAt_const t 0
  apply hd.congr_of_eventuallyEq
  have hdom : ∀ᶠ s in 𝓝 t, ∀ i : Fin 3, -1 < y s i ∧ y s i < 1 := by
    apply Filter.eventually_all.mpr
    intro i
    have hy : ContinuousAt (fun s => y s i) t := by simpa only [hreal] using (vary i).continuousAt
    exact hy.eventually (Ioo_mem_nhds (interior_component hb i).1 (interior_component hb i).2)
  filter_upwards [hdom] with s hs
  have hnorm := conf_norm_range (y s) (fun i => ⟨(hs i).1.le,(hs i).2.le⟩)
  have hnum := energy_eq_model (P s) (by simpa only [hreal] using hnorm)
  simp only [hreal] at hnum
  have hf : (totalEnergy (P s)).real = unordered (fun i j => (charge (P s) i j).real) := by
    unfold unordered
    rw [← orderedSum (fun i j => (charge (P s) i j).real)]
    simp [totalEnergy,rowEnergy,foldReal,Value.nat]
  exact hnum.symm.trans hf

theorem pathSecondWith (x d : Par) (t : ℝ) (hb : CandidateBox (x+t • d))
    (P : ℝ → Fin 3 → Value) (hreal : ∀ s k, (P s k).real = (x+s • d) k) :
    HasDerivAt (fun s => unordered (lineFirst (P s) d)) (unordered (lineSecond (P t) d)) t := by
  let y := fun s : ℝ => x + s • d
  have vary (i : Fin 3) : HasDerivAt (fun s => (P s i).real) (d i) t := by
    simp only [hreal,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (HasDerivAt.fun_add (hasDerivAt_const t (x i)) ((hasDerivAt_id' t).mul_const (d i))).congr_deriv (by simp)
  have hel (i : Fin 3) : 0 < 1-(P t i).real^2 := by
    have h := interior_component hb i
    simp only [hreal]
    change 0 < 1-(y t i)^2
    have h' : -1 < y t i ∧ y t i < 1 := h
    nlinarith [mul_pos (show 0 < 1 - y t i by linarith [h'.2]) (show 0 < 1+y t i by linarith [h'.1])]
  have hsep (i j : Fin 20) (hij : i < j) : 0 < 2-2*(gram (rows (P t) i) (rows (P t) j)).real := by
    rw [realGram, numericRows_eq_conf, numericRows_eq_conf]
    simp only [hreal]
    linarith [wide_dot_lt_one hb hij.ne]
  unfold unordered
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  by_cases h : i<j
  · simp only [if_pos h]
    exact chargeSecond P d t vary hel i j (hsep i j h)
  · simp only [if_neg h]
    exact hasDerivAt_const t 0

theorem pathFirst (x d : Par) (t : ℝ) (hb : CandidateBox (x+t • d)) :
    HasDerivAt (fun s : ℝ => energy (conf (x+s • d)))
      (unordered (lineFirst (represented (x+t • d)) d)) t :=
  pathFirstWith x d t hb (fun s => represented (x+s • d)) (fun s k => represented_real _ k)
#print axioms pathFirst
end T20.Numeric
