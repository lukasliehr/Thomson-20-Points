import T20.Rank.BandPrice
namespace T20.Rank
open CaseGeometry FaceBinning FaceQueue
noncomputable section

/-- The only local price data needed after the checked nonedge bands. -/
def LocalPrices : Prop := ∀ r : Fin 1169, ∀ Y : Config, admissible Y → stationary Y →
  ∀ h : Hull (maskFor r) Y, Fits (assignment h (edges (graphId (fileFor r)))) (entryDomain r) →
    lowEnergy Y → facePrices r Y

theorem of_local_prices (two : Valence.twoMark.Valid Valence.two)
    (bounds : ∀ r p, Bands.priceBounds r p) (pay : LocalPrices) (r : Fin 1169) :
    RecordGoal r := by
  intro Y hy hs h fit
  by_cases hu : lowEnergy Y
  · have b := Bands.all_bands (r:=r) hy hs hu ⟨h,fit⟩ two (bounds r)
    exact rank_price r Y hy h b (pay r Y hy hs h fit hu)
  · unfold lowEnergy at hu
    exact (by norm_num : (150881568334 : ℝ) / 10^9 = 150.881568334).trans_lt (lt_of_not_ge hu)

#print axioms of_local_prices
end
end T20.Rank
