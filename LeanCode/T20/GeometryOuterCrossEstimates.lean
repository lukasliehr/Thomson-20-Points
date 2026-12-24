import T20.GeometryOuterCrossRadial

/-! Exact closed chord intervals and all twelve radial inequalities. -/
noncomputable section
namespace T20.Crossing
open T20.Separation T20.GeometryDiagonal

def Table.covers (t : Table) (p : Edge) : Prop :=
  t.params.off = 0 ∧
  (t.start:ℤ)^2 * 1000 ≤ (2000 - 2*hi p)*((2:ℤ)^t.params.s)^2 ∧
  (2000 - 2*lo p)*((2:ℤ)^t.params.s)^2 ≤
    (CAP.UniPos.lastCut t.start t.cuts:ℤ)^2 * 1000

instance (t : Table) (p : Edge) : Decidable (t.covers p) := by unfold Table.covers; infer_instance

theorem covers_all (p : Edge) (k : Fin 3) : (univariate p k).covers p := by
  cases p <;> fin_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem checked (p : Edge) (k : Fin 3) :
    (univariate p k).arithmetic p k = true := by
  cases p <;> fin_cases k <;> decide +kernel

theorem edge_upper (p : Edge) : hi p < (1000:ℤ) := by cases p <;> decide

theorem Table.interval {p : Edge} {t : Table} (h : t.covers p) {u : ℝ}
    (hu : inBox p u) :
    ((t.start:ℝ)-t.params.off)/2^t.params.s ≤ Real.sqrt (2-2*u) ∧
    Real.sqrt (2-2*u) ≤ ((CAP.UniPos.lastCut t.start t.cuts:ℝ)-t.params.off)/2^t.params.s := by
  have a : (t.start:ℝ)^2 * 1000 ≤ (2000 - 2*(hi p:ℝ))*((2:ℝ)^t.params.s)^2 := by
    exact_mod_cast h.2.1
  have b : (2000 - 2*(lo p:ℝ))*((2:ℝ)^t.params.s)^2 ≤
      (CAP.UniPos.lastCut t.start t.cuts:ℝ)^2*1000 := by exact_mod_cast h.2.2
  change (lo p:ℝ) ≤ 1000*u ∧ 1000*u ≤ (hi p:ℝ) at hu
  rw [h.1,Nat.cast_zero,sub_zero,sub_zero]
  exact
    have hp : 0 < ((2:ℝ)^t.params.s)^2 := by positivity
    ⟨Real.le_sqrt_of_sq_le
      (by rw [div_pow,div_le_iff₀ hp]; linarith only [a,mul_le_mul_of_nonneg_right hu.2 hp.le]),
      Real.sqrt_le_iff.mpr ⟨by positivity,
        by rw [div_pow,le_div_iff₀ hp]; linarith only [b,mul_le_mul_of_nonneg_right hu.1 hp.le]⟩⟩

theorem trial {p : Edge} {u : ℝ} (hu : inBox p u) (k : Fin 3) :
    0 ≤ radial p k (Real.sqrt (2-2*u)) :=
  let h := Table.interval (covers_all p k) hu
  Table.sound (checked p k) h.1 h.2

theorem gain_estimate {p : Edge} {Y : Config} (hy : admissible Y)
    {i j : Label} (hij : i ≠ j) (hb : inBox p (gram Y i j)) :
    minor p (gram Y i j) ≤ ‖Y i - Y j‖⁻¹ * charge p (gram Y i j) := by
  have h := trial hb 0
  have hq : Real.sqrt (2-2*gram Y i j) = ‖Y i-Y j‖ :=
    by rw [Separation.gram_chord hy,
      show 2-2*(1-‖Y i-Y j‖^2/2) = ‖Y i-Y j‖^2 by ring,Real.sqrt_sq (norm_nonneg _)]
  simp only [Fin.val_zero, hq, radial, ← Separation.gram_chord hy i j] at h
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij)))).mpr
    (sub_nonneg.mp h)

theorem abs_estimate {p : Edge} {Y : Config} (hy : admissible Y)
    {i j : Label} (hij : i ≠ j) (hb : inBox p (gram Y i j)) :
    |approx p (gram Y i j) - ‖Y i - Y j‖⁻¹^3| ≤ scaled (er p) := by
  have h₁ := trial hb 1
  have h₂ := trial hb 2
  have hq : Real.sqrt (2-2*gram Y i j) = ‖Y i-Y j‖ :=
    by rw [Separation.gram_chord hy,
      show 2-2*(1-‖Y i-Y j‖^2/2) = ‖Y i-Y j‖^2 by ring,Real.sqrt_sq (norm_nonneg _)]
  simp only [show (1:Fin 3).val = 1 by rfl,show (2:Fin 3).val = 2 by rfl,hq,radial,
    ← Separation.gram_chord hy i j] at h₁ h₂
  exact
    have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij))) 3
    have hl := (div_le_iff₀ hp).mpr (by linarith only [h₂] :
      (1:ℝ) ≤ (approx p (gram Y i j) + scaled (er p)) * ‖Y i - Y j‖^3)
    have hr := (le_div_iff₀ hp).mpr (by linarith only [h₁] :
      (approx p (gram Y i j) - scaled (er p)) * ‖Y i - Y j‖^3 ≤ (1:ℝ))
    by rw [inv_pow,← one_div]; exact abs_le.mpr ⟨by linarith,by linarith⟩

end T20.Crossing

