import T20.Chamber.MoveBandPrice
import T20.Chamber.MoveState
namespace T20.Chamber.Move
open Finset CaseGeometry FaceBinning
noncomputable section

open FaceLeaf0 (firstV secondV)
open T20.Rank (lowIdx highIdx)

theorem coherent : ∀ r : Row, ∀ p : PairId,
    contact r p = isEdge r p ∧ endpoints p = (firstV p,secondV p) := by decide +kernel

def bandCheck (r : Id) (p : PairId) :=
  isEdge (kind r) p=false →
    ((lowIdx (pricesFor r) p.val:ℤ) ≤ limit r p false + 4096 ∨
      Bands.Lower (kind r) p (entryDomain r) (pricesFor r)) ∧
    (limit r p true+4096 ≤ (highIdx (pricesFor r) p.val:ℤ) ∨
      Bands.Upper (kind r) p (entryDomain r) (pricesFor r))
instance (r p) : Decidable (bandCheck r p) := by unfold bandCheck;infer_instance

theorem band_limits {r : Id} {Y : Config} (trial : Trial r Y) (d : Bands.Realization r Y)
    (checks : ∀ p,bandCheck r p) : coversBands r Y := by
  obtain ⟨hy,hs,hull,hu⟩ := trial.1
  intro p ne
  change isEdge (kind r) p = false at ne
  have loc := trial_bounds trial p
  have h := (coherent (kind r) p).1.trans ne
  simp only [position,h,if_false,Bool.false_eq_true,raw,(coherent (kind r) p).2] at loc
  obtain ⟨lo,hi⟩ := checks p ne
  rw [Harmonic.dot3_inner]
  unfold inProposedBand
  constructor
  · rcases lo with st|b
    · have eq : (lowIdx (pricesFor r) p.val:ℝ) ≤ (limit r p false:ℝ)+4096 := by exact_mod_cast st
      change _ ≤ product Y (firstV p) (secondV p)
      linarith only [loc.1,eq]
    · exact Bands.lower_price hy hs hu d p b
  · rcases hi with st|b
    · have eq : (limit r p true:ℝ)+4096 ≤ (highIdx (pricesFor r) p.val:ℝ) := by exact_mod_cast st
      change product Y (firstV p) (secondV p) ≤ _
      linarith only [loc.2,eq]
    · exact Bands.upper_price hy hs hu Valence.twoValid d p ne b

def Prices (r : Id) := ∀ Y, Trial r Y → Bands.Realization r Y → facePrices r Y
def Complete : Prop := ∀ r, Prices r
theorem cut {r : Id} (links : aligned r) (bounds : ∀ p,bandCheck r p)
    (fees : recordOK r=true) (pr : Prices r) {Y : Config} (h : Trial r Y) : False := by
  have fit := realized links h
  have gt := rank_price r fees Y h.1.1 h.1.2.2.1 (band_limits h fit bounds) (pr Y h fit)
  exact (not_lt_of_ge (h.1.2.2.2 : energy Y ≤ 150.881568334))
    ((by norm_num : (150.881568334:ℝ) = 150881568334/10^9).trans_lt gt)

theorem all_cuts (links : ∀ r,aligned r) (bounds : ∀ r p,bandCheck r p)
    (fees : ∀ r,recordOK r=true) (pr : Complete) : ∀ t, CutComparisons t := by
  intro r n h Y hy state trial
  let v := identifying r n
  have e := lookup r n h
  have input : Trial v Y := by
    unfold Trial v
    rw [e.1,e.2]
    exact ⟨hy,state,trial⟩
  exact cut (links v) (bounds v) (fees v) (pr v) input

#print axioms all_cuts
end
end T20.Chamber.Move
