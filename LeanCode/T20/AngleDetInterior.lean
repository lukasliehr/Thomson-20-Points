import T20.AngleCuts8
namespace T20.AngleCells
open CertRange GridSupport SphericalAngle
noncomputable section

theorem parameter {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, lerp s a b = x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with eq|lt
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    unfold lerp
    linarith only [hx.1,hx.2,eq]
  · have p := sub_pos.mpr lt
    refine ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hx.1) p.le,(div_le_one p).mpr (by linarith [hx.2])⟩,?_⟩
    unfold lerp
    field_simp [p.ne']
    <;> ring

theorem cast_corner (u v w : R) (c : Fin 8) :
    (cornerD u v w c:ℝ) = cornerS 0 u.lo u.hi v.lo v.hi w.lo w.hi c := by
  unfold cornerD dpoly endpoint cornerS corner support
  split <;> split <;> split <;> push_cast <;> ring

theorem det_interior {u v w : R} {r : ℚ} (h : detPass u v w r) {x y z : ℝ}
    (hx : u.Holds x) (hy : v.Holds y) (hz : w.Holds z) :
    ((1/r^2:ℚ):ℝ) ≤ det x y z := by
  obtain ⟨s,hs,rfl⟩ := parameter hx
  obtain ⟨t,ht,rfl⟩ := parameter hy
  obtain ⟨a,ha,rfl⟩ := parameter hz
  let d : ℝ := ((1/r^2:ℚ):ℝ)
  let f := cornerS 0 u.lo u.hi v.lo v.hi w.lo w.hi
  let W := weight s t a
  have rp := h.1
  have l (c : Fin 8) : d ≤ f c := by
    have p : 1/r^2 ≤ cornerD u v w c := (div_le_iff₀ (sq_pos_of_pos rp)).mpr (h.2 c)
    exact (Rat.cast_le (K:=ℝ)).mpr p |>.trans_eq (cast_corner u v w c)
  have mean : d ≤ FaceCell.mean W f := by
    calc
      d = ∑ c, W c*d := by rw [← Finset.sum_mul,show ∑ c,W c=1 from weight_sum s t a,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (l c) (weight_nonneg hs ht ha c)
  have same (p q b : ℝ) : det p q b = support 0 p q b := by simp [det,support]
  rw [same,curvature]
  have corr (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (x : ℝ) : 0 ≤ p*(1-p)*x^2 :=
    mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (sq_nonneg _)
  exact mean.trans (by linarith only [corr s hs ((u.hi:ℝ)-u.lo),corr t ht ((v.hi:ℝ)-v.lo),corr a ha ((w.hi:ℝ)-w.lo)])

theorem det_bounds {u v w : R} {r : ℚ} (h : detPass u v w r) {x y z : ℝ}
    (hx : u.Holds x) (hy : v.Holds y) (hz : w.Holds z) :
    0 < det x y z ∧ (R.mk 0 r).Holds (Real.sqrt (det x y z))⁻¹ := by
  have d := det_interior h hx hy hz
  have rp := h.1
  have dp : (0:ℚ)<1/r^2 := by positivity
  exact ⟨(Rat.cast_pos.mpr dp).trans_le d,AngleCurvature.invRoot dp d rp.le (by field_simp [rp.ne']; norm_num)⟩
#print axioms det_bounds
end
end T20.AngleCells
