import T20.GeometryStrongCrossing
import Mathlib.Tactic

noncomputable section
namespace T20.GeometryStrongCrossing

theorem interval_for {s : ℝ} (hs : s ∈ Set.Ico (0:ℝ) (1/4)) :
    ∃ i : Fin 2500, (lo i:ℝ) ≤ s ∧ s ≤ (hi i:ℝ) := by
  have hsn : 0 ≤ 10000*s := mul_nonneg (by norm_num) hs.1
  let n := ⌊10000*s⌋₊
  let i : Fin 2500 := ⟨n,(Nat.floor_lt hsn).mpr (by norm_num; linarith [hs.2])⟩
  refine ⟨i,?_,?_⟩
  · have h := Nat.floor_le hsn
    change ((lo i:ℚ):ℝ) ≤ s
    simp only [lo,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    exact (div_le_iff₀ (by norm_num)).mpr (by simpa only [mul_comm s, i, n] using h)
  · have h := Nat.lt_floor_add_one (10000*s)
    simp only [hi,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat]
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa only [mul_comm s, i, n] using h.le)

theorem par_bounds : ∀ j, (0:ℚ)<p j ∧ p j<B ∧ B<b ∧ b<1 := by decide +kernel

/-- Transfer the seven rational crossing rows to all real chord imbalances.
Here the truncated row uses its lower endpoint in the norm and its upper
endpoint in the cap, as in the numerical certificate. -/
theorem real_row (j : Fin 7) {s C : ℝ} (hs : s ∈ Set.Ico (0:ℝ) (1/4))
    (hC : 0 ≤ C)
    (he : C*(1-(0.765+0.013*s)) ≤ 0.765+0.013*s-((p j:ℝ)+(1-(p j:ℝ))*s^2))
    (hproj : (p j:ℝ)+(1-(p j:ℝ))*s ≤ 0.765+0.013*C)
    (hr : (p j:ℝ)+(1-(p j:ℝ))*s^2 ≤ 0.7125+0.2875*C^2) :
    ∃ i : Fin 2500, (lo i:ℝ) ≤ s ∧ s ≤ (hi i:ℝ) ∧ C ≤ (c j i:ℝ) ∧ Conclusions j i := by
  obtain ⟨i,hl,hu⟩ := interval_for hs
  have hpar := par_bounds j
  have hp : (p j:ℝ) < 0.765 := by
    have hp := (Rat.cast_lt (K:=ℝ)).mpr hpar.2.1
    norm_num [B] at hp ⊢
    exact hp
  have h0 : (0:ℝ) ≤ lo i := by exact_mod_cast (show (0:ℚ) ≤ lo i by unfold lo; positivity)
  have E : (e i:ℝ) = 0.765+0.013*(hi i:ℝ) := by norm_num [e,B,b] <;> ring
  have R : (r j i:ℝ) = (p j:ℝ)+(1-(p j:ℝ))*(lo i:ℝ)^2 := by push_cast [r]; ring
  have lower : (r j i:ℝ) ≤ (p j:ℝ)+(1-(p j:ℝ))*s^2 := by
    rw [R]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_self_le_mul_self h0 hl) (show 0≤1-(p j:ℝ) by linarith)]
  have ehi : (e i:ℝ) < 1 := by exact_mod_cast (allBins j i).1
  have eupper : 0.765+0.013*s ≤ (e i:ℝ) := by rw [E]; linarith only [hu]
  have c_upper : C ≤ (c j i:ℝ) := by
    push_cast [c]
    apply (le_div_iff₀ (sub_pos.mpr ehi)).mpr
    linarith only [mul_le_mul_of_nonneg_left eupper hC,he,eupper,lower]
  have hm' : (p j:ℝ)+(1-(p j:ℝ))*(lo i:ℝ) ≤ 0.765+0.013*(c j i:ℝ) := by
    linarith only [hproj,mul_le_mul_of_nonneg_left hl (show 0≤1-(p j:ℝ) by linarith),c_upper]
  have hm : p j+(1-p j)*lo i ≤ B+(b-B)*c j i := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast [B,b]
    norm_num at ⊢
    linarith only [hm']
  have hR' : (r j i:ℝ) ≤ 0.7125+0.2875*(c j i:ℝ)^2 := by
    nlinarith only [lower,hr,mul_self_le_mul_self hC c_upper]
  have hR : r j i ≤ P+(1-P)*(c j i)^2 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast [P]
    norm_num at ⊢
    linarith only [hR']
  exact ⟨i,hl,hu,c_upper,bounds _ _ (by exact_mod_cast hC.trans c_upper) hm hR⟩

end T20.GeometryStrongCrossing
