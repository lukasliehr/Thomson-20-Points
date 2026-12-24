import T20.GeometryValHighResult
import T20.GeometryValSevenResult
noncomputable section
namespace T20.DegreeEvents
open Finset Separation
theorem neighbors_antitone (Y : Config) (i : Label) {a b : ℝ} (h : a≤b) :
    neighbors Y i b ⊆ neighbors Y i a := by
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,h.trans (mem_filter.mp hj).2⟩
theorem contact_degree_at_most_seven {Y : Config} (hy : minimizes Y) (i : Label) :
    (neighbors Y i 0.425).card≤7 := by
  have h := card_le_card (neighbors_antitone Y i (by norm_num : (0.415:ℝ)≤0.425))
  have hv := Valence.high_minimizer hy i
  omega
theorem seven_needs_weaker_spoke {Y : Config} (hy : minimizes Y) (i : Label)
    (d : (neighbors Y i 0.425).card=7) :
    ∃ j∈neighbors Y i 0.425, gram Y i j < 0.465 := by
  by_contra! no
  have incl : neighbors Y i 0.425⊆neighbors Y i 0.465 := fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,no j hj⟩
  have h := card_le_card incl
  have hv := Valence.seven_minimizer hy i
  omega
end T20.DegreeEvents
