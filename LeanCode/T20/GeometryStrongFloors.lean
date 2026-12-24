import T20.GeometryCrossingContinuum

noncomputable section
namespace T20.GeometryStrongCrossing

theorem floors (j : Fin 7) {s C : ℝ} (hs : s ∈ Set.Ico (0:ℝ) (1/4)) (hC : 0≤C)
    (he : C*(1-(0.765+0.013*s)) ≤ 0.765+0.013*s-((p j:ℝ)+(1-(p j:ℝ))*s^2))
    (hproj : (p j:ℝ)+(1-(p j:ℝ))*s ≤ 0.765+0.013*C)
    (hr : (p j:ℝ)+(1-(p j:ℝ))*s^2 ≤ 0.7125+0.2875*C^2) :
    let Pj := (p j:ℝ)
    let ρ := (1-C)/2
    (((row j).2.1:ℝ)/10000 <
      max (0.778-(0.778-Pj+(1-Pj)*s)/ρ) (2*0.765-0.778-2*(0.765-Pj)/ρ)) ∧
    (((row j).2.2:ℝ)/10000 < 2*(Pj+(1-Pj)*s^2-C^2)/(1-C^2)-1) := by
  intro Pj ρ
  obtain ⟨i,hl,hu,hD,hR⟩ := real_row j hs hC he hproj hr
  let D : ℝ := (c j i:ℝ)
  let r₀ : ℝ := (r j i:ℝ)
  have hD0 : 0≤D := hC.trans hD
  have hD1 : D<1 := by dsimp [D]; exact_mod_cast hR.1
  have hpos : 0<(1-D)/2 := by linarith
  have hlarge : (1-D)/2 ≤ ρ := by dsimp [ρ]; linarith
  have pbound : Pj<0.765 := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr (par_bounds j).2.1
    norm_num [B] at h ⊢
    exact h
  have hA := (Rat.cast_lt (K:=ℝ)).mpr hR.2.1
  have hB := (Rat.cast_lt (K:=ℝ)).mpr hR.2.2
  push_cast [side,b,B] at hA
  push_cast [crossFloor] at hB
  have frac (n m : ℝ) (hn : 0≤n) (hnm : n≤m) : n/ρ ≤ m/((1-D)/2) :=
    div_le_div₀ (hn.trans hnm) hnm hpos hlarge
  have f1 := frac (0.778-Pj+(1-Pj)*s) (0.778-Pj+(1-Pj)*(hi i:ℝ))
    (by linarith [mul_nonneg (show 0≤1-Pj by linarith) hs.1])
    (by linarith only [mul_le_mul_of_nonneg_left hu (show 0≤1-Pj by linarith)])
  have f2 := frac (2*(0.765-Pj)) (2*(0.765-Pj)) (by linarith) le_rfl
  constructor
  · refine hA.trans_le (max_le_max ?_ ?_) <;> dsimp [D,Pj,ρ] at f1 f2 ⊢ <;> linarith only [f1,f2]
  · have lc : 0≤(lo i:ℝ) := by exact_mod_cast (show (0:ℚ)≤lo i by unfold lo; positivity)
    have hlr : r₀ ≤ Pj+(1-Pj)*s^2 := by
      change ((r j i):ℝ) ≤ _
      push_cast [r]
      dsimp [Pj]
      nlinarith only [mul_le_mul_of_nonneg_left (mul_self_le_mul_self lc hl) (show 0≤1-(p j:ℝ) by linarith)]
    have hss : s^2≤1 := by nlinarith only [mul_self_le_mul_self hs.1 hs.2.le]
    let r' := Pj+(1-Pj)*s^2
    have hru : r'≤1 := by dsimp [r']; nlinarith only [mul_nonneg (show 0≤1-Pj by linarith) (sub_nonneg.mpr hss)]
    have hc2 : C^2 ≤ D^2 := by nlinarith only [mul_self_le_mul_self hC hD]
    have hden : 0<1-D^2 := by nlinarith only [mul_self_lt_mul_self hD0 hD1]
    have hden' : 0<1-C^2 := by linarith
    have hh : (1-r')/(1-C^2) ≤ (1-r₀)/(1-D^2) :=
      div_le_div₀ (by linarith) (by linarith only [hlr]) hden (by linarith)
    have id (q d : ℝ) (hd : 0<1-d^2) : 2*(q-d^2)/(1-d^2)-1 = 1-2*((1-q)/(1-d^2)) := by
      field_simp
      ring
    change _ < 2*(r'-C^2)/(1-C^2)-1
    change ((row j).2.2:ℝ)/10000 < 2*(r₀-D^2)/(1-D^2)-1 at hB
    rw [id _ _ hden] at hB
    rw [id _ _ hden']
    linarith only [hB,hh]
end T20.GeometryStrongCrossing
