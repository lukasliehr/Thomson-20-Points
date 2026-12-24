import T20.GeometryValTwoCurves
import T20.GeometryPoleSelection
import T20.SepCap
noncomputable section
namespace T20.Valence
open T20.Separation T20.DegreeEvents T20.Inner Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem twoBudget : 150882635448*2^48*1000 + 320867408401723*2*2*10^9 < two.income*1000*10^9 := by decide +kernel

theorem twoEnergy_of_valid (proof : twoMark.Valid two) {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (cap : ∀ i j,i≠j → gram Y i j ≤ 0.778) (p : I) (S : Finset I) (hom : S⊆available p)
    (hcard : S.card=2) (each : ∀ j∈S,(740/1000:ℝ)≤gram Y p j)
    (hsum : 2*(765/1000:ℝ)≤∑ j∈S,gram Y p j) : 150.882635448 < energy Y := by
  have h := marked_bound two twoMark proof two_balance ha hs cap p S hom hcard (by
    intro j hj
    have hne := Ne.symm (mem_erase.mp (hom hj)).1
    change 740≤1000*gram Y p j ∧ 1000*gram Y p j≤778
    exact ⟨by linarith only [each j hj],by linarith only [cap _ _ hne]⟩) (by
    intro j hj
    have hne := Ne.symm (mem_erase.mp (mem_sdiff.mp hj).1).1
    change ((-1000:ℤ):ℝ)≤1000*gram Y p j ∧ 1000*gram Y p j≤778
    norm_num only [Int.cast_neg,Int.cast_ofNat]
    exact ⟨by linarith only [gram_neg_one ha p j],by linarith only [cap _ _ hne]⟩) (by
    intro i j hne
    change ((-1000:ℤ):ℝ)≤1000*gram Y i j ∧ 1000*gram Y i j≤778
    norm_num only [Int.cast_neg,Int.cast_ofNat]
    exact ⟨by linarith only [gram_neg_one ha i j],by linarith only [cap _ _ hne]⟩)
  have hb : (150882635448:ℝ)*2^48*1000+320867408401723*2*2*10^9 < (two.income:ℝ)*1000*10^9 := by exact_mod_cast twoBudget
  rw [hcard, show twoMark.price=(320867408401723:ℝ)/2^48 by norm_num [twoMark,Mark.price],
    show twoMark.mean=(767:ℝ)/1000 by norm_num [twoMark,Mark.mean]] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [hb,hsum,h]
theorem twoSpokes_le_of_valid (proof : twoMark.Valid two) {Y : Config} (ha : admissible Y) (hs : stationary Y) (hu : energy Y≤150.881568334) {p j k : I} (hj : p≠j) (hk : p≠k) (hjk : j≠k) :
    (gram Y p j+gram Y p k)/2 < 0.765 := by
  by_contra! bad
  have cap : ∀ i j,i≠j → gram Y i j<0.778 := cap0778 ha hs hu
  have sb (x : I) (hx : x∈({j,k}:Finset I)) : (740/1000:ℝ) ≤ gram Y p x := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> linarith [cap p _ hj,cap p _ hk]
  have h := twoEnergy_of_valid proof ha hs (fun i l e => (cap i l e).le) p {j,k}
    (by simp [available,insert_subset_iff,singleton_subset_iff,Ne.symm hj,Ne.symm hk])
    (by simp [hjk]) sb (by rw [sum_pair hjk]; linarith)
  linarith only [h,hu]
theorem twoSpokes_of_valid (proof : twoMark.Valid two) {Y : Config} (ha : minimizes Y) {p j k : I} (hj : p≠j) (hk : p≠k) (hjk : j≠k) :
    (gram Y p j+gram Y p k)/2 < 0.765 := by
  by_contra! bad
  have cap : ∀ i j,i≠j → gram Y i j<0.778 := minimizer_cap0778 ha
  have sb (x : I) (hx : x∈({j,k}:Finset I)) : (740/1000:ℝ) ≤ gram Y p x := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> linarith [cap p _ hj,cap p _ hk]
  have h := twoEnergy_of_valid proof ha.1 (stationary_of_minimizes ha) (fun i l e => (cap i l e).le) p {j,k}
    (by simp [available,insert_subset_iff,singleton_subset_iff,Ne.symm hj,Ne.symm hk])
    (by simp [hjk]) sb (by rw [sum_pair hjk]; linarith)
  linarith only [h,minimizer_ceiling ha]
#print axioms twoSpokes_of_valid
end T20.Valence
