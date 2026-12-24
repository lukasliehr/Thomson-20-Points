import T20.ReferenceStage
namespace T20.ReferenceStage
open Marked TerminalDomain ReferenceHull CaseGeometry Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def stage (r : Fin 11) : Fin 12 := ⟨r.val,by have := r.isLt; omega⟩
theorem marked_interval : ∀ r : Fin 11, (boxes (stage r))[orbitId r]! = ((witness r).lo,(witness r).hi) := by decide +kernel

def markedBasePrice (r : Fin 11) (Y : Config) : ℝ :=
  ((witness r).base:ℝ) + ∑ e ∈ orbitPairs (orbitId r),
    ev (1000*product Y e.1 e.2) (witness r).price

/-- The only numeric inputs on the reference terminal are the eleven physical
price inequalities and the two penalized energy inequalities on their original boxes. -/
theorem localizes_reference (Y : Config) (h : Hull mask0 Y) (hy : admissible Y) (hu : energy Y ≤ 150.881568334)
    (marks : ∀ r : Fin 11, InBox (boxes (stage r)) (Y ∘ sourcePerm) →
      markedBasePrice r (Y ∘ sourcePerm) ≤ energy Y)
    (coarse : InBox a45Bounds (Y ∘ sourcePerm) → 150.881533082532498892 ≤
      energy Y + pairCorrection a45Extra (Y ∘ sourcePerm))
    (fine : InBox r8cBounds (Y ∘ sourcePerm) → 150.881568327600213190 ≤
      energy Y + pairCorrection r8cExtra (Y ∘ sourcePerm)) :
    Local.gramDistance (Y ∘ sourcePerm) Numeric.referenceConfig < 0.005658 := by
  let Z := Y ∘ sourcePerm
  let t := fun e : Marked.Pair => product Z e.1 e.2
  have hz : admissible Z := ⟨hy.1.comp sourcePerm.injective,fun i => hy.2 (sourcePerm i)⟩
  have energy_eq : energy Z = energy Y := energy_congruent ⟨LinearIsometryEquiv.refl ℝ V,sourcePerm,fun _ => rfl⟩
  have comp (r : Fin 11) (prev : Earlier t r) : Comparison (witness r) (orbitPairs (orbitId r)) t (energy Y) := by
    have needs_eq : needs (stage r) = requirements r := by
      unfold needs
      rw [dif_pos (show (stage r).val < 11 from r.isLt)]
      rfl
    have p : Prior (stage r) Z := by simpa only [Prior,needs_eq,Earlier] using prev
    have hb := stage_box h hy (stage r) p
    refine ⟨?_,marks r hb⟩
    intro e he
    obtain ⟨ij,orb⟩ := mem_filter.mp he |>.2
    have hh := hb e.1 e.2 ij
    rw [orb,marked_interval] at hh
    exact hh
  have finalFloors := contacts_after_marks t (energy Y) (by norm_num [ceiling] at *; exact hu) comp
  have p : Prior (11:Fin 12) Z := by
    intro j hj
    exact (finalFloors j).2.1
  have a45 : InBox a45Bounds Z := stage_box h hy 11 p
  apply localization_of_comparisons Z hz (energy_eq.trans_le hu) a45
  · rw [energy_eq]; exact coarse a45
  · intro box; rw [energy_eq]; exact fine box
#print axioms localizes_reference
end
end T20.ReferenceStage
