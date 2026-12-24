import T20.Rank.Labels
import T20.Rank.Cover
import T20.GlobalCases
namespace T20.Rank
open FaceQueue CaseGeometry FaceBinning
noncomputable section

/-- A restricted comparison for the 952 signed coefficients at one original
source address, at its recorded resolution and the exact propagated cut box. -/
def PhysicalRequest (t : Fin 2) (f : Fin 5) (j : Nat) : Prop :=
  ∀ Y : Config, admissible Y → stationary Y → ∀ h : Hull (mask t) Y,
    Fits (assignment h (edges t)) (domain (rawEntry f j)) → 150881568334/(10:ℝ)^9 < energy Y

/-- Any low-energy competitor on either terminal hull realizes a priced
prefix or leaf interval for the original or the involuted labelling. -/
theorem physical_case (t : Fin 2) (Y : Config) (hy : admissible Y) (hs : stationary Y)
    (h : Hull (mask t) Y) :
    ∃ (f : Fin 5) (j : Nat) (Z : Config), graphId f=t ∧ BoundRequest f j ∧
    Congruent Z Y ∧ admissible Z ∧ stationary Z ∧ ∃ hZ : Hull (mask t) Z,
    Fits (assignment hZ (edges t)) (domain (rawEntry f j)) := by
  rcases bin_cover t (assignment h (edges t)) with ⟨f,j,ht,req,fit⟩|⟨f,j,ht,req,fit⟩
  · exact ⟨f,j,Y,ht,req,⟨LinearIsometryEquiv.refl ℝ V,Equiv.refl _,fun _ => rfl⟩,hy,hs,h,fit⟩
  · let σ := relabel t
    have same : Congruent (Y∘σ) Y := ⟨LinearIsometryEquiv.refl ℝ V,σ,fun _ => rfl⟩
    exact ⟨f,j,Y∘σ,ht,req,same,admissible_congruent same hy,Valence.stationarity hs σ,hull_symm t h,
      (bin_symm t h) ▸ fit⟩

theorem terminal_reduction (t : Fin 2)
    (prices : ∀ f j, graphId f=t → BoundRequest f j → PhysicalRequest t f j) :
    ∀ Y : Config, admissible Y → stationary Y → Hull (mask t) Y → lowEnergy Y → False := by
  intro Y hy hs h hu
  obtain ⟨f,j,Z,ht,req,same,az,sz,hz,fit⟩ := physical_case t Y hy hs h
  have low := prices f j ht req Z az sz hz fit
  rw [energy_congruent same] at low
  exact (not_lt_of_ge hu) (by norm_num at low ⊢; exact low)

/-- The exact archive obligations remaining for the two fields of TerminalRemainder. -/
theorem both_rows (prices : ∀ f j, BoundRequest f j → PhysicalRequest (graphId f) f j) :
    (∀ Y : Config, admissible Y → stationary Y → Hull TerminalDomain.mask3 Y → lowEnergy Y → False) ∧
    (∀ Y : Config, admissible Y → stationary Y → Hull TerminalDomain.mask4 Y → lowEnergy Y → False) :=
  ⟨terminal_reduction 0 (fun f j e h => e ▸ prices f j h),
   terminal_reduction 1 (fun f j e h => e ▸ prices f j h)⟩
#print axioms physical_case
#print axioms both_rows
end
end T20.Rank
