import T20.ReferenceComparison
import T20.OctaComparison
import T20.TerminalPositions

namespace T20
open CaseGeometry TerminalDomain ReferenceHull ReferenceStage Routing
noncomputable section

/-- The only remaining inequalities on the reference hull, restricted to the
checked domains and expressed on the certificate objectives themselves. -/
structure ReferencePrices (Y : Config) : Prop where
  marks : ∀ r : Fin 11, InBox (boxes (stage r)) (Y ∘ sourcePerm) →
    markedBasePrice r (Y ∘ sourcePerm) ≤ energy Y
  coarse : InBox a45Bounds (Y ∘ sourcePerm) →
    150.881533082532498892 ≤ energy Y + pairCorrection a45Extra (Y ∘ sourcePerm)
  fine : InBox r8cBounds (Y ∘ sourcePerm) →
    150.881568327600213190 ≤ energy Y + pairCorrection r8cExtra (Y ∘ sourcePerm)

def OctaFactors (Y : Config) : Prop :=
  (∑ t : Fin 1140, Octa.residual t Y) - Octa.traceCost ≤ Octa.totalPrice Y

/-- Each remaining statement uses its original source labels and exact C19 mask. -/
structure TerminalRemainder : Prop where
  reference : ∀ Y : Config, admissible Y → stationary Y → Hull mask0 Y → lowEnergy Y → ReferencePrices Y
  restricted34744 : ∀ Y : Config, admissible Y → stationary Y → Hull mask1 Y → lowEnergy Y → False
  restricted47496 : ∀ Y : Config, admissible Y → stationary Y → Hull mask2 Y → lowEnergy Y → False
  tree48704 : ∀ Y : Config, admissible Y → stationary Y → Hull mask3 Y → lowEnergy Y → False
  tree48705 : ∀ Y : Config, admissible Y → stationary Y → Hull mask4 Y → lowEnergy Y → False
  octa48736 : ∀ Y : Config, admissible Y → stationary Y → Hull mask5 Y → lowEnergy Y → OctaFactors Y

namespace TerminalRemainder
theorem reference_case (proofs : TerminalRemainder) (r : CensusPosition) (key : r.isTerminal terminal0)
    (Y : Config) (hy : admissible Y) (hs : stationary Y) (h : Hull r.mask Y) (hu : lowEnergy Y) :
    labelledClose Y := by
  have hmask : r.mask = mask0 := mask_of_terminal r 0 key
  rw [hmask] at h
  obtain ⟨hm,hc,hf⟩ := proofs.reference Y hy hs h hu
  exact ⟨sourcePerm,(localizes_reference Y h hy hu hm hc hf).le⟩

theorem other_cases (proofs : TerminalRemainder) (t : Terminal)
    (ht : t ∈ [terminal1,terminal2,terminal3,terminal4,terminal5])
    (r : CensusPosition) (key : r.isTerminal t) (Y : Config) (hy : admissible Y)
    (hs : stationary Y) (h : Hull r.mask Y) (hu : lowEnergy Y) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · have hm : r.mask = mask1 := mask_of_terminal r 1 key
    exact proofs.restricted34744 Y hy hs (hm ▸ h) hu
  · have hm : r.mask = mask2 := mask_of_terminal r 2 key
    exact proofs.restricted47496 Y hy hs (hm ▸ h) hu
  · have hm : r.mask = mask3 := mask_of_terminal r 3 key
    exact proofs.tree48704 Y hy hs (hm ▸ h) hu
  · have hm : r.mask = mask4 := mask_of_terminal r 4 key
    exact proofs.tree48705 Y hy hs (hm ▸ h) hu
  · have hm : r.mask = mask5 := mask_of_terminal r 5 key
    rw [hm] at h
    have low := Octa.energy_lower hy h (proofs.octa48736 Y hy hs h hu)
    exact (not_lt_of_ge (hu : energy Y ≤ 150.881568334)) ((by norm_num : (150.881568334:ℝ) < 150.883431334061779539).trans_le low)
#print axioms reference_case
#print axioms other_cases
end TerminalRemainder
end
end T20
