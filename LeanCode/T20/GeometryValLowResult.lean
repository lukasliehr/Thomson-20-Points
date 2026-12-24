import T20.GeometryValCheckLowT0
import T20.GeometryValCheckLowT1
import T20.GeometryValCheckLowT2
import T20.GeometryValCheckLowT3
import T20.GeometryValLowCurves
import T20.GeometryValSelection
import T20.SepCap
noncomputable section
namespace T20.Valence
open T20.Separation T20.DegreeEvents T20.Inner Finset
theorem low_valid : low.Valid :=
 ⟨LowCurves.inverse,LowCurves.radial,lowChecked0,lowChecked1,lowChecked2,lowChecked3⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem low_integer_bound : 150881715906*2^48 < low.income*10^9 := by decide +kernel

theorem low_energy {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (cap : ∀ i j,i≠j → gram Y i j ≤ 0.778) (p : I)
    (event : (neighbors Y p 0.425).card≤3) :
    150.881715906 < energy Y := by
  obtain ⟨S,hom,hcard,hN⟩ := low_class (by decide : 3≤19) event
  have L := selected_bound low low_valid Data.low_balance ha hs cap p S hom hcard (by
    intro j hj
    have hne := Ne.symm (mem_erase.mp (hom hj)).1
    change ((-1000:ℤ):ℝ)≤1000*gram Y p j ∧ 1000*gram Y p j≤778
    norm_num only [Int.cast_neg,Int.cast_ofNat]
    exact ⟨by linarith only [gram_neg_one ha p j],by linarith only [cap _ _ hne]⟩) (by
    intro j hj
    change ((-1000:ℤ):ℝ)≤1000*gram Y p j ∧ 1000*gram Y p j≤425
    norm_num only [Int.cast_neg,Int.cast_ofNat]
    exact ⟨by linarith only [gram_neg_one ha p j],by linarith only [hN j hj]⟩) (by
    intro i j hne
    change ((-1000:ℤ):ℝ)≤1000*gram Y i j ∧ 1000*gram Y i j≤778
    norm_num only [Int.cast_neg,Int.cast_ofNat]
    exact ⟨by linarith only [gram_neg_one ha i j],by linarith only [cap _ _ hne]⟩)
  have hreal : (150881715906:ℝ)*2^48 < (low.income:ℝ)*10^9 := by exact_mod_cast low_integer_bound
  linarith only [hreal,L]

theorem low_minimizer {Y : Config} (ha : minimizes Y) (p : I) :
    3<(neighbors Y p 0.425).card := by
  by_contra! hh
  have h := low_energy ha.1 (stationary_of_minimizes ha) (fun i j e => (minimizer_cap0778 ha i j e).le) p hh
  linarith only [h,minimizer_ceiling ha]
#print axioms low_energy
#print axioms low_minimizer
end T20.Valence
