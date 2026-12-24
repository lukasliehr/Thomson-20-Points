import T20.GeometryValCheckHighT0
import T20.GeometryValCheckHighT1
import T20.GeometryValCheckHighT2
import T20.GeometryValCheckHighT3
import T20.GeometryValHighCurves
import T20.GeometryValSelection
import T20.SepCap
noncomputable section
namespace T20.Valence
open T20.Separation T20.DegreeEvents T20.Inner Finset
theorem high_valid : high.Valid :=
 ⟨HighCurves.inverse,HighCurves.radial,highChecked0,highChecked1,highChecked2,highChecked3⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem high_integer_bound : 150896031126*2^48 < high.income*10^9 := by decide +kernel

theorem high_energy {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (cap : ∀ i j,i≠j → gram Y i j ≤ 0.778) (p : I)
    (event : 8≤(neighbors Y p 0.415).card) :
    150.896031126 < energy Y := by
  obtain ⟨S,hom,hcard,hN⟩ := high_class event
  have L := selected_bound high high_valid Data.high_balance ha hs cap p S hom hcard (by
    intro j hj
    have hne := Ne.symm (mem_erase.mp (hom hj)).1
    change 415≤1000*gram Y p j ∧ 1000*gram Y p j≤778
    exact ⟨by linarith only [hN j hj],by linarith only [cap _ _ hne]⟩) (by
    intro j hj
    have hne := Ne.symm (mem_erase.mp (mem_sdiff.mp hj).1).1
    change ((-1000:ℤ):ℝ)≤1000*gram Y p j ∧ 1000*gram Y p j≤778
    norm_num only [Int.cast_neg,Int.cast_ofNat]
    exact ⟨by linarith only [gram_neg_one ha p j],by linarith only [cap _ _ hne]⟩) (by
    intro i j hne
    change ((-1000:ℤ):ℝ)≤1000*gram Y i j ∧ 1000*gram Y i j≤778
    norm_num only [Int.cast_neg,Int.cast_ofNat]
    exact ⟨by linarith only [gram_neg_one ha i j],by linarith only [cap _ _ hne]⟩)
  have hreal : (150896031126:ℝ)*2^48 < (high.income:ℝ)*10^9 := by exact_mod_cast high_integer_bound
  linarith only [hreal,L]

theorem high_minimizer {Y : Config} (ha : minimizes Y) (p : I) :
    (neighbors Y p 0.415).card<8 := by
  by_contra! hh
  have h := high_energy ha.1 (stationary_of_minimizes ha) (fun i j e => (minimizer_cap0778 ha i j e).le) p hh
  linarith only [h,minimizer_ceiling ha]
#print axioms high_energy
#print axioms high_minimizer
end T20.Valence
