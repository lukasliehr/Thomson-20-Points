import T20.ShortArc.Exclude
import T20.Gap.Ranges
open scoped RealInnerProductSpace
namespace T20.ShortArc
open CaseGeometry Finset
noncomputable section

variable {Y : Config} (F : Faceted Y) (ha : admissible Y) (hs : stationary Y)
    (hu : lowEnergy Y) (bound : Crossing.ExcludeMarked)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,0.805 < ⟪n,Y i⟫)

include ha hs hu bound cap in
theorem no_common {i j z : Label}
    (iz : i≠z) (jz : j≠z) (miss : ¬ Pair.PackedEdge F.mask i j)
    (none : ¬∃ k, Pair.Shared F.mask i j k)
    (mode : Regime ⟪Y i,Y j⟫ ⟪Y i,Y z⟫ ⟪Y j,Y z⟫) : False := by
  by_cases chosen : Pair.PackedEdge F.mask i z
  · apply exclude_missing F ha hs hu bound cap jz iz (fun e => miss (reverse_edge F e))
      (fun ⟨k,y,x⟩ => none ⟨k,x,y⟩) (fun e => none ⟨z,chosen,e⟩)
    rw [real_inner_comm (Y i) (Y j)]
    rcases mode with m|m
    · exact .inl ⟨m.1,m.2.2,m.2.1⟩
    · exact .inr ⟨m.1,m.2.2,m.2.1⟩
  · exact exclude_missing F ha hs hu bound cap iz jz miss none chosen mode

include ha hs hu bound cap in
theorem distance_three (checks : Gap.RangeChecks) (i j : Label)
    (ij : i ≠ j) (miss : ¬ Pair.PackedEdge F.mask i j)
    (none : ¬∃ k, Pair.Shared F.mask i j k) : product Y i j ≤ -(1/25) := by
  by_contra! bad
  unfold product at bad
  rcases le_total 0.025 ⟪Y i,Y j⟫ with light|heavy
  · have upper := missing F ha hs hu bound ij miss
    obtain ⟨z,hz,h₁,h₂⟩ := checks.light ha hs hu ij
      ⟨light,upper.trans (by norm_num : (0.445:ℝ)≤0.56)⟩
    exact no_common F ha hs hu bound cap (mem_erase.mp (mem_erase.mp hz).2).1.symm
      (mem_erase.mp hz).1.symm miss none (.inl ⟨light,h₁,h₂⟩)
  · have lower : -0.040 ≤ ⟪Y i,Y j⟫ := by linarith only [bad]
    obtain ⟨z,hz,h₁,h₂⟩ := checks.heavy ha hs hu ij ⟨lower,heavy⟩
    exact no_common F ha hs hu bound cap (mem_erase.mp (mem_erase.mp hz).2).1.symm
      (mem_erase.mp hz).1.symm miss none (.inr ⟨lower,h₁,h₂⟩)

#print axioms distance_three
end
end T20.ShortArc
