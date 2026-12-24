import T20.GeometryValCheckSevenT0
import T20.GeometryValCheckSevenT1
import T20.GeometryValCheckSevenT2
import T20.GeometryValCheckSevenT3
import T20.GeometryValSevenCurves
import T20.GeometryValSelection
import T20.SepCap
noncomputable section
namespace T20.Valence
open T20.Separation T20.DegreeEvents T20.Inner Finset
theorem seven_valid : seven.Valid :=
 ⟨SevenCurves.inverse,SevenCurves.radial,sevenChecked0,sevenChecked1,sevenChecked2,sevenChecked3⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem seven_integer_bound : 150884779173*2^48 < seven.income*10^9 := by decide +kernel

theorem seven_energy {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (cap : ∀ i j,i≠j → gram Y i j ≤ 0.778) (p : I)
    (event : 7≤(neighbors Y p 0.465).card) :
    150.884779173 < energy Y := by
  obtain ⟨S,hom,hcard,hN⟩ := high_class event
  have L := selected_bound seven seven_valid Data.seven_balance ha hs cap p S hom hcard (by
    intro j hj
    have hne := Ne.symm (mem_erase.mp (hom hj)).1
    change 465≤1000*gram Y p j ∧ 1000*gram Y p j≤778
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
  have hreal : (150884779173:ℝ)*2^48 < (seven.income:ℝ)*10^9 := by exact_mod_cast seven_integer_bound
  linarith only [hreal,L]

theorem seven_minimizer {Y : Config} (ha : minimizes Y) (p : I) :
    (neighbors Y p 0.465).card<7 := by
  by_contra! hh
  have h := seven_energy ha.1 (stationary_of_minimizes ha) (fun i j e => (minimizer_cap0778 ha i j e).le) p hh
  linarith only [h,minimizer_ceiling ha]
#print axioms seven_energy
#print axioms seven_minimizer
end T20.Valence
