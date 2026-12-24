import T20.CandidateSeparation
import Mathlib.Tactic.FieldSimp

namespace T20.Numeric
theorem rootBoxParam (p : Fin 3 → ℝ) (hp : ∀ i, |p i-seed i| ≤ 1/(10:ℝ)^104) :
    ∃ (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1), (fun i => (narrow i (u i) (hu i)).real) = p := by
  let d : ℝ := ((10^104 : ℕ) : ℝ)
  have hd : 0 < d := by norm_num [d]
  let u : Fin 3 → ℝ := fun i => ((p i - seed i)*d + 1)/2
  have hu (i) : 0 ≤ u i ∧ u i ≤ 1 := by
    have h : |p i - seed i| ≤ 1/d := by simpa [d] using hp i
    obtain ⟨hl,hr⟩ := abs_le.mp h
    rw [← neg_div] at hl
    have ha := (div_le_iff₀ hd).mp hl
    have hb := (le_div_iff₀ hd).mp hr
    dsimp [u]; constructor <;> linarith
  refine ⟨u,hu,?_⟩
  funext i
  change seed i + ((↑(1 : ℕ) : ℝ)/d) * ((↑(2 : ℕ) : ℝ)*(u i)-(↑(1 : ℕ) : ℝ)) = p i
  norm_num only [Nat.cast_one,Nat.cast_ofNat]
  dsimp only [u]
  field_simp [hd.ne'] <;> ring

theorem energy_at_root_box (p : Fin 3 → ℝ) (hp : ∀ i, |p i - seed i| ≤ 1/(10:ℝ)^104) (hb : CandidateBox p) :
    e₀ < energy (conf p) ∧ energy (conf p) < e₀ + 1/10^100 := by
  obtain ⟨u,hu,hv⟩ := rootBoxParam p hp
  let v := fun i => narrow i (u i) (hu i)
  have hE := energy_eq_model v (by rw [show (fun k => (v k).real) = p from hv]; exact conf_norm p hb)
  rw [show (fun k => (v k).real) = p from hv] at hE
  have hbound := narrowEnergy u hu
  change eFloor.real < (totalEnergy v).real ∧ (totalEnergy v).real < _ at hbound
  have he : eFloor.real = e₀ := by norm_num [eFloor,e₀,Value.rat]
  simpa only [hE,he] using hbound
#print axioms energy_at_root_box
end T20.Numeric
