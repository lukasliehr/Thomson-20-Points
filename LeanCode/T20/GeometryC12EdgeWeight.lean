import T20.GeometryC12Edge

open scoped RealInnerProductSpace
noncomputable section
namespace T20.GeometryC12Weights

theorem chi_abs {a b c : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hx : ⟪a,c⟫<1) (hy : ⟪b,c⟫<1) : |chi ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫| ≤ 1 := by
  have chord (v : V) (hv : ‖v‖=1) : Real.sqrt (2-2*⟪v,c⟫)=‖v-c‖ := by
    calc
      _ = Real.sqrt (‖v-c‖^2) := congrArg _ (by rw [norm_sub_sq_real,hv,hc]; ring)
      _ = _ := Real.sqrt_sq (norm_nonneg _)
  have hp : 0<‖a-c‖*‖b-c‖ := by rw [←chord a ha,←chord b hb]; exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  have e : ⟪a-c,b-c⟫ = 1+⟪a,b⟫-⟪a,c⟫-⟪b,c⟫ := by
    simp only [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq,hc,real_inner_comm c b]
    ring
  rw [chi,chord a ha,chord b hb,←e,abs_div,abs_of_pos hp]
  exact (div_le_one hp).mpr (abs_real_inner_le_norm _ _)

theorem edge_sum {a b c d n : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (A : ⟪n,a⟫=1) (B : ⟪n,b⟫=1) (C : ⟪n,c⟫=1) (D : ⟪n,d⟫≤1)
    (ht : -1<⟪a,b⟫) (hp : 0<vol a b c) (hm : vol a b d<0)
    (hx : ⟪a,c⟫<1) (hy : ⟪b,c⟫<1) (hx' : ⟪a,d⟫<1) (hy' : ⟪b,d⟫<1) :
    0≤chi ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫+chi ⟪a,b⟫ ⟪a,d⟫ ⟪b,d⟫ := by
  have h := support_sum ha hb A B C D ht hp hm
  let c₀ := (1+⟪a,b⟫-⟪a,c⟫-⟪b,c⟫)/vol a b c
  let d₀ := (1+⟪a,b⟫-⟪a,d⟫-⟪b,d⟫)/(-vol a b d)
  change 0≤c₀+d₀ at h
  have hh := tilt_mono (show -c₀≤d₀ by linarith)
  rw [tilt_odd] at hh
  rw [chi_formula ht hx hy hp (vol_sq ha hb hc),chi_formula ht hx' hy' (neg_pos.mpr hm)
    (by simpa using vol_sq ha hb hd),←mul_add]
  exact mul_nonneg (Real.sqrt_nonneg _) (by change 0≤tilt c₀+tilt d₀; linarith)

theorem retained_edge {a b c d n : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (A : ⟪n,a⟫=1) (B : ⟪n,b⟫=1) (C : ⟪n,c⟫=1) (D : ⟪n,d⟫≤1)
    (ht : ⟪a,b⟫∈Set.Icc (0.2736:ℝ) 0.778) (hp : 0<vol a b c) (hm : vol a b d<0)
    (hx : ⟪a,c⟫<1) (hy : ⟪b,c⟫<1) (hx' : ⟪a,d⟫<1) (hy' : ⟪b,d⟫<1) :
    let z := (0.778-⟪a,b⟫)/(0.778-0.2736)
    let C₀ := chi ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫
    let D₀ := chi ⟪a,b⟫ ⟪a,d⟫ ⟪b,d⟫
    0≤bank0 z*(C₀+D₀)+(bank1 z+bank2 z*(1-z))*(edgeF C₀+edgeF D₀) := by
  intro z C₀ D₀
  have h := edge_sum ha hb hc hd A B C D (by linarith [ht.1]) hp hm hx hy hx' hy'
  change 0≤C₀+D₀ at h
  obtain ⟨cl,cu⟩ := abs_le.mp (chi_abs ha hb hc hx hy)
  obtain ⟨dl,du⟩ := abs_le.mp (chi_abs ha hb hd hx' hy')
  change -1≤C₀ at cl
  change C₀≤1 at cu
  have hf := edgeF_mono (a:=-C₀) (b:=D₀) ⟨by linarith,by linarith⟩ ⟨dl,du⟩ (by linarith)
  rw [edgeF_odd] at hf
  have hw := delaunay (z:=z) (by
    refine ⟨div_nonneg (sub_nonneg.mpr ht.2) (by norm_num),?_⟩
    exact (div_le_one (by norm_num : (0:ℝ)<0.778-0.2736)).mpr (by linarith [ht.1]))
  exact add_nonneg (mul_nonneg hw.1 h) (mul_nonneg hw.2.1 (by linarith))

#print axioms retained_edge
end T20.GeometryC12Weights
