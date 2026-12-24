import T20.GeometryValStarCurves
import T20.GeometryPoleSelection
import T20.SepCap
noncomputable section
namespace T20.Valence
open T20.Separation T20.DegreeEvents T20.Inner Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem starBudget : 150887385405*2^48*1000 + 458302550403636*3*1*10^9 < star.income*1000*10^9 := by decide +kernel

theorem starEnergy_of_valid (proof : starMark.Valid star) {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (cap : ∀ i j,i≠j → gram Y i j ≤ 0.778) (p : I) (S : Finset I) (hom : S⊆available p)
    (hcard : S.card=3) (each : ∀ j∈S,(690/1000:ℝ)≤gram Y p j)
    (hsum : 3*(749/1000:ℝ)≤∑ j∈S,gram Y p j) : 150.887385405 < energy Y := by
  have h := marked_bound star starMark proof star_balance ha hs cap p S hom hcard (by
    intro j hj
    have hne := Ne.symm (mem_erase.mp (hom hj)).1
    change 690≤1000*gram Y p j ∧ 1000*gram Y p j≤778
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
  have hb : (150887385405:ℝ)*2^48*1000+458302550403636*3*1*10^9 < (star.income:ℝ)*1000*10^9 := by exact_mod_cast starBudget
  rw [hcard, show starMark.price=(458302550403636:ℝ)/2^48 by norm_num [starMark,Mark.price],
    show starMark.mean=(750:ℝ)/1000 by norm_num [starMark,Mark.mean]] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [hb,hsum,h]
theorem threeSpokes_le_of_valid (proof : starMark.Valid star) {Y : Config} (ha : admissible Y) (hs : stationary Y) (hu : energy Y≤150.881568334) {p i j k : I}
    (hi : p≠i) (hj : p≠j) (hk : p≠k) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (gram Y p i+gram Y p j+gram Y p k)/3 < 0.749 := by
  by_contra! bad
  have cap : ∀ i j,i≠j → gram Y i j<0.778 := cap0778 ha hs hu
  have sb (x : I) (hx : x∈({i,j,k}:Finset I)) : (690/1000:ℝ) ≤ gram Y p x := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> linarith [cap p _ hi,cap p _ hj,cap p _ hk]
  have h := starEnergy_of_valid proof ha hs (fun i l e => (cap i l e).le) p {i,j,k}
    (by simp [available,insert_subset_iff,singleton_subset_iff,Ne.symm hi,Ne.symm hj,Ne.symm hk])
    (by simp [hij,hik,hjk]) sb (by rw [sum_insert (by simp [hij,hik]),sum_pair hjk]; linarith)
  linarith only [h,hu]
theorem threeSpokes_of_valid (proof : starMark.Valid star) {Y : Config} (ha : minimizes Y) {p i j k : I}
    (hi : p≠i) (hj : p≠j) (hk : p≠k) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (gram Y p i+gram Y p j+gram Y p k)/3 < 0.749 := by
  by_contra! bad
  have cap : ∀ i j,i≠j → gram Y i j<0.778 := minimizer_cap0778 ha
  have sb (x : I) (hx : x∈({i,j,k}:Finset I)) : (690/1000:ℝ) ≤ gram Y p x := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> linarith [cap p _ hi,cap p _ hj,cap p _ hk]
  have h := starEnergy_of_valid proof ha.1 (stationary_of_minimizes ha) (fun i l e => (cap i l e).le) p {i,j,k}
    (by simp [available,insert_subset_iff,singleton_subset_iff,Ne.symm hi,Ne.symm hj,Ne.symm hk])
    (by simp [hij,hik,hjk]) sb (by rw [sum_insert (by simp [hij,hik]),sum_pair hjk]; linarith)
  linarith only [h,minimizer_ceiling ha]
#print axioms threeSpokes_of_valid
end T20.Valence
