import T20.NarrowBounds
import T20.SepInterpolate

noncomputable section
namespace T20.Separation

theorem trial_box : CandidateBox Numeric.seed := by
  have h (i : Fin 3) := Numeric.seedMargin i
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  change 693/1000 + 0.0001 < Numeric.seed 0 ∧ Numeric.seed 0 + 0.0001 < (693+1)/1000 at e0
  change 542/1000 + 0.0001 < Numeric.seed 1 ∧ Numeric.seed 1 + 0.0001 < (542+1)/1000 at e1
  change 819/1000 + 0.0001 < Numeric.seed 2 ∧ Numeric.seed 2 + 0.0001 < (819+1)/1000 at e2
  exact ⟨⟨by linarith [e0.1],by linarith [e0.2]⟩,⟨by linarith [e1.1],by linarith [e1.2]⟩,⟨by linarith [e2.1],by linarith [e2.2]⟩⟩

theorem trial_energy : energy (conf Numeric.seed) < 150.881568334 :=
  (Numeric.energy_at_root_box Numeric.seed (fun i => by simp) trial_box).2.trans
    (by norm_num [e₀])

theorem minimizer_ceiling {Y : Config} (hy : minimizes Y) : energy Y < 150.881568334 :=
  (hy.2 _ (conf_admissible _ trial_box)).trans_lt trial_energy

end T20.Separation
